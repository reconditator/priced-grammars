/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars

/-!
# Statements — Chapter IV: The extension: charges that read the pricing below

This file states, as one Lean theorem per clause, the results labelled IV.1, … of *Stochastic
Context-Free Grammars and the Harmonic Mean*. Each theorem's docstring opens with its label and the
statement. Each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`, so the theorem is the library's result assembled into the statement. Each
theorem's name says what the theorem proves, in the library's words; where the theorem restates one
theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name. A statement about a witness grammar has a name
that begins `witness_` and names the grammar. The docstring head carries a key, such as E-IV-1, and
a label, IV.1, by which these docstrings cite the statement; the printed book numbers its results by
their place in its chapters. A label with a `D`, such as IV.D3, names a definition; the ones used
here are listed under Modeling decisions. Two paragraphs recur in the docstrings. `Reading:` says
how the binders encode the sentence: which Lean object each symbol is, and how a quantifier or
hypothesis is carried. `Widened:` says where the theorem is more general than its clause in the
chapter's usual setting: a hypothesis it does not use, a wider range, or a fact it adds; the clause
in that setting follows. The clause is the statement a label names; words in quotation marks after a
label, or set beside the clause, are the wording the theorem formalises.

## Main results

* `diversityPricing_certificate`, `diversityPricing_congr_on_component` (IV.1): for every export
  vector and share vector on a productive skeleton, the charge read from the exports is positive,
  the cut skeleton is productive, its operator has exactly one nonnegative fixed point, and the
  pricing output is proper and strictly positive, with a bound below one on the radius of every
  component's block.
* the clauses E-IV-2(a)–(f) (IV.2, the ticket): on a productive skeleton there is exactly one
  Diversity export vector at every share vector, with value at least `1` at every rule, so the
  Diversity charge lies in `(0,1]` with a positive least charge; the family is registered
  against the cost-family contract with no added hypothesis.
* `exportIter_eq_diversityExportVectorAt`, `diversityFamily_exists_componentSupply` (IV.3): the
  lagged global iteration is exact at every rule of closure size at most `k` from pass `k` on, so as
  many passes as there are rules give the Diversity export vector.
* `diversity_chargedLfpLedger`, `exportVector_componentLedger` (IV.4, IV.5): a component's exports
  are read from its own solve and shares through one linear solve of its block.
* `diversity_exitBalancing`, `diversityBase_rows_div_of_isExit` (IV.6, IV.7): two exits of a rule
  stand in the ratio of their shares times the ratio of what they commit to below; a stay is drawn
  below that ratio by the factor `e^{−g}` of its stay gain; at the base the exit ratios hold at
  every depth at once.
* `diversity_allExit_maximality`, `diversity_acyclicBelow_maximality` (IV.9, IV.10): at an all-exit
  rule the equal-share row uniquely maximises the row entropy plus the average log of what the
  productions commit to below; on a part acyclic below, the base law is uniform on the finitely many
  derivations, and over share vectors the diversity at the Diversity charge is at most the number of
  derivations.
* `exists_isShareVector_lt_exportMap_of_mem_cycComponents` (IV.12): from a rule that reaches a
  cyclic component, the diversity at the frozen charge is unbounded over share vectors that agree
  outside the component, so no share vector maximises it.
* the clauses E-IV-13(a)–(f), `summable_componentOccupancy_meanMat` (IV.13, IV.14): the occupancy of
  every component is finite at every priced grammar; with no cyclic component strictly below, the
  stay-free derivations from a rule are equally likely at the base.
* `diversityBase_safePricing`, `diversityFrozen_contract`, `diversityCharge_enclosure` (IV.17,
  IV.19, IV.21): the base is admissible and safely priced; frozen, its charge keeps every share
  vector safe and its solved charges are a certified start whenever one evaluation shows them a
  super- or subsolution; at equal shares, certified intervals on the exports below give certified
  intervals on the charge of a component.

## Modeling decisions

The docstrings use the conventions below; a `Reading:` paragraph repeats one where the statement
turns on it.

* **Words.** The component of a rule is the set of rules it reaches that reach it back. A production
  is a *stay* when it references its rule's own component and an *exit* when it does not; a stay is
  *mixed* when it also references a rule outside the component, and *plain* otherwise. A component
  is *cyclic* when one of its rules references the component, *linear* when it is cyclic and no
  production references it more than once, *branching* when some production references it twice or
  more. The *cut skeleton* keeps, at every production, only the references into the rule's own
  component; the *piece* of a derivation is the part of it at its root that stays in the root's
  component. The *variety* of a rule is the diversity of the law on its derivations, the exponential
  of the entropy, and `below(p)` is the product, over the references of `p` outside the component,
  of the export vector's values there: at the Diversity export vector, of the varieties `p` commits
  to. The *gate* is the test that every rule the start reaches is productive. A charge is *frozen*
  when it is solved once and then held while the shares change; it is *data* when it is a fixed
  function of the production's own content. A law is *level fair* at a rule when derivations with
  the same number of stays in their piece have the same probability.
* **Definitions by label.** I.D4: charges, cost families and their contract (`CostFamily`,
  `UniformCostFamily`); I.D13: masks (`G.KeptSet`, `G.maskSub`); II.D2: the derivation law; II.D6:
  entropy and diversity (`G.derivationDiversity`); II.D13: cut pricings, their pieces and their cut
  laws (`G.CutPricing`, `G.piece`); II.D15: a law read in a second accounting (`G.chartInv`);
  II.D20: the charge of the cheapest derivation (`G.minDerivationCharge`); IV.D1: mixed and plain
  stays, all-exit rules; IV.D2: export vectors, `below` and the charge read from an export vector;
  IV.D3: the Diversity pricing; IV.D6: data charges and frozen charges; IV.D7: downward closure and
  closure size; IV.D8: acyclic below; IV.D12: the Diversity family.

* **Skeleton.** `G : Skeleton V`, `V` a `Fintype` with decidable equality. Every rule has a
  production (`n_R ≥ 1`, part of the type), and the standing skeleton is productive:
  `hG : G.Productive`. The docstrings do not repeat this hypothesis; the theorems that do without it
  have no `hG`. A start `s` is read only where a statement binds one: preconditioning at `s`
  (IV.2(e),(f), IV.17), reachability from `s` (IV.17(e), IV.20(a),(c),(d), IV.20′), derivations from
  `s` (IV.18(b)).
* **Admissibility** is exactly `G.IsAdmissibleGrammar s γ` (preconditioned at `s`,
  productive, charge positive on every active production); nothing else is assumed.
* **The Diversity family.** The Diversity charge is registered as a cost family,
  `diversityFamily V : CostFamily V` (IV.D12), against the cost-family contract
  `CostFamily.HasSkeletonTicket`; registration adds no hypothesis (IV.2(f)).
* **Charges and shares** are production functions `G.ProdFun`; the skeleton's `cost` field is
  never read. A share vector is `G.IsShareVector m`; equal shares `𝟙` are `G.equalShares`; the unit
  charge `γ ≡ 1` is `G.unitCharge`.
* **Export vector.** `pool : V → ℝ` with `∀ S, 0 < pool S`. `below_pool(p)` is
  `Condensation.below G pool R p`, `γ_pool` is `Condensation.charge G pool`. The cut skeleton
  `G_cut` is `Condensation.cutGraph G` (same productions, `Production` is `G.Production`).
* **The Diversity pricing at `(pool, m)` (IV.D3).** `Γ̄_{pool,m} = G.diversityChargedLfp pool m`
  (the from-zero solve of `G_cut`), `Γ̄_{pool,m}(·) = G.diversityProdCharge pool m`,
  `P = G.diversityRows pool m` (drawn on `G`), `M = G.diversityMean pool m` (on `G`), `M_C` the
  block `Matrix.blockOn M C`, `d = G.diversityChargePerNode pool m`,
  `N_walk = Condensation.walkCount G Γ̄_{pool,m}`, `g = G.stayGain pool m`,
  `inSum = Condensation.inSum G Γ̄_{pool,m}`. The pricing output of a skeleton at a charge and a
  share vector is `G.chart γ m` at the solve `G.chargedLfp γ m`.
* **Diversity and the base.** `eff_{pool,m}` (the diversity of the cut law) is
  `G.exportMap m pool`; a Diversity export vector at `m` is `G.IsDiversityExportVector m pool`, the
  vector at `m` is `G.diversityExportVectorAt m`; `eff_D = G.diversityExportVector`,
  `γ_D = G.diversityCharge`, the base `B_D = G.diversityBase` (export vector, charge, equal shares,
  solved charges, production charges, rows). The Diversity charge is solved once per skeleton
  and frozen: "at the frozen charge `γ_D` and shares `m`" is the pricing
  `G.diversityRows G.diversityExportVector m`, and `eff_m` is its diversity
  `G.exportMap m G.diversityExportVector`. No statement re-supplies a charge from changed shares.
* **Components.** `C(R) = Condensation.component G R`; stays, exits `Condensation.IsStay`,
  `IsExit`; all-exit `Condensation.IsAllExit`; acyclic / linear / branching
  `Condensation.IsAcyclicComponent`, `IsLinearComponent`, `IsBranchingComponent`; outside-uniform
  `Condensation.IsOutsideUniform`; cyclic components `Condensation.cycComponents G`; entry rules
  `Condensation.entryRules`; closure size `Condensation.closureSize`; strictly below
  `Condensation.StrictlyBelow G S R`; downward closure `Condensation.downClosure G R` (reflexive);
  acyclic below `Condensation.IsAcyclicBelow`.
* **Laws.** A derivation from `R` is `τ : G.Derivation R`; its probability under rows `Q` is
  `τ.prob Q` (the product of the rows over its applications, II.D2); `Der(R)` has cardinality
  `Nat.card (G.Derivation R)`; entropy/diversity `G.derivationDiversity Q R`; the piece
  `G.piece τ`, stay count `G.stayCount τ`, stay-free `G.IsStayFree τ`. Properness, positivity,
  subcriticality of rows: `G.IsProperLaw`, `G.IsPositiveLaw`, `G.IsSubcriticalLaw`; the mean
  matrix of a law is `G.meanMatrix Q`.
* **Radii and occupancy of a block:** `Matrix.componentRadius M C`, `componentOccupancy M C`,
  whole radius `Matrix.realRadius M`.
* **Junk values.** Where an object has a junk value that could satisfy a conclusion trivially (the
  diversity's junk `1` when the entropy family is not summable), the statement also asserts the
  non-junk fact (summability of the entropy family).
* **Witness grammars** are `abbrev`s defined here; tokens are not part of a skeleton, so a
  production is recorded by its multiplicities only; decimals are stated as intervals of half a unit
  in the last digit given (`…` truncations as `[x, x + 10^{-d})`).

## Scope

This file proves nothing new: every theorem is `exact` of a term over the library. The claim of each
theorem is its type; a `Reading:` paragraph explains how the type encodes the sentence and adds
nothing to it. Besides the theorems, the file defines the witness grammars it names and the
abbreviation `totalSizeThrough`; the facts about the witnesses are proved in the library, much of it
under `PricedGrammars/Witness/`. Maximality is stated at all-exit rules
(`diversity_allExit_maximality`) and on parts acyclic below (`diversity_acyclicBelow_maximality`);
from a rule that reaches a cyclic component `exists_isShareVector_lt_exportMap_of_mem_cycComponents`
states that no share vector maximises the diversity. No open question is stated here.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars.Book.ChapterIV

/-! ### Shared witness grammars -/

/-- WITNESS grammar of IV.19(e) (also read by IV.16(b)): `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t₁ | … | t₄` —
rule `0` is
`A` (production `0` is `a`, production `1` references `T` once and `A` twice), rule `1` is `T` with
four terminal productions. -/
abbrev tripleGrammar : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 2 else 4)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p.val = 1 then (if S = 0 then 2 else 1) else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0


/-! ### IV.1 — the Diversity pricing at any export vector is a safe pricing; its certificate -/

/-- **E-IV-1(a)–(d)** (IV.1 (a)–(d)).
For every export vector `pool` and share vector `m` on a productive skeleton:
(a) `γ_pool ∈ (0,∞)` at every production and `G_cut` is productive;
(b) `Φ_{γ_pool,m}` on `G_cut` has exactly one nonnegative fixed point, it is `Γ̄_{pool,m} > 0`, the
limit of every fair iteration from every nonnegative start; `P` is proper and strictly positive;
(c) on every component `Γ̄_{pool,m} = d + M_C Γ̄_{pool,m}`, `d ≥ min_C γ_pool`, and
`ρ(M_C) ≤ 1 − min_C d / max_C Γ̄_{pool,m} < 1`; `(Γ̄_{pool,m}, Γ̄_{pool,m}(·), m)` is
share-accounted on `G_cut` with implied charge `γ_pool`;
(d) the cut law on `G` is subcritical, `ρ(M) = max_C ρ(M_C) < 1`.

Reading: `d ≥ min γ_pool` is read per component: `d(R)` is at least every lower bound of `γ_pool`
on the productions of the rules of `C(R)` (positivity of that minimum is (a)).
Reading: "`< 1`" in (c) is stated as `0 < min_C d / max_C Γ̄_{pool,m}`; `max_C ρ(M_C)` in (d) is the
supremum of `Matrix.componentRadius M (C(R))` over rules `R`.
Reading: `Γ̄_{pool,m}` is the object `G.diversityChargedLfp pool m`; (b) states that it is the fixed
point. -/
theorem diversityPricing_certificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    -- (a)
    (∀ R (p : G.Production R), 0 < Condensation.charge G pool R p) ∧
    (Condensation.cutGraph G).Productive ∧
    -- (b)
    (∃! W : V → ℝ,
      (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m W) ∧
    (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m
      (G.diversityChargedLfp pool m) ∧
    (∀ R, 0 < G.diversityChargedLfp pool m R) ∧
    (∀ U : ℕ → Finset V, Skeleton.IsFair U → ∀ x₀ : V → ℝ, (∀ S, 0 ≤ x₀ S) →
      Tendsto
        (fun t => (Condensation.cutGraph G).chargedIter (Condensation.charge G pool) m U x₀ t)
        atTop (𝓝 (G.diversityChargedLfp pool m))) ∧
    G.IsProperLaw (G.diversityRows pool m) ∧ G.IsPositiveLaw (G.diversityRows pool m) ∧
    -- (c)
    (∀ R, G.diversityChargedLfp pool m R = G.diversityChargePerNode pool m R +
      ∑ S ∈ Condensation.component G R, G.diversityMean pool m R S * G.diversityChargedLfp pool
          m S)
          ∧
    (∀ R (c : ℝ), (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      c ≤ Condensation.charge G pool S q) → c ≤ G.diversityChargePerNode pool m R) ∧
    (∀ R, Matrix.componentRadius (G.diversityMean pool m) (Condensation.component G R) ≤
        1 - (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m) ∧
      0 < (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode pool m) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargedLfp pool m)) ∧
    (Condensation.cutGraph G).IsShareAccounted (G.diversityChargedLfp pool m)
      (G.diversityProdCharge pool m) m ∧
    (Condensation.cutGraph G).impliedCharge (G.diversityChargedLfp pool m)
      (G.diversityProdCharge pool m) = Condensation.charge G pool ∧
    -- (d)
    G.IsSubcriticalLaw (G.diversityRows pool m) ∧
    Matrix.realRadius (G.diversityMean pool m) =
      ⨆ R, Matrix.componentRadius (G.diversityMean pool m) (Condensation.component G R) ∧
    Matrix.realRadius (G.diversityMean pool m) < 1 := by
  exact Skeleton.diversityPricing_certificate G hG pool hpool m hm

/-- **E-IV-1(e)** (IV.1 (e)). *Decoupling:* `Γ̄_{pool,m}|_C`, `P|_C` and `M_C` are functions of
`γ_pool|_C` and `m|_C` alone: two Diversity pricings whose charges agree on the productions of the
rules of `C = C(R)` and whose shares agree there have the same from-zero solve on `C`, the same
rows at the rules of `C`, and the same entries of `M` on `C × C`.

Reading: "functions of `γ_pool|_C` and `m|_C`" is stated as agreement of two pricings at two
export vectors and two share vectors whose restrictions to `C` agree.

Widened: productivity, the positivity of `pool` and `pool'` and
the share-vector conditions on `m` and `m'` are not read, nor is `T ∈ C` in the third clause (it
holds at every `T`). -/
theorem diversityPricing_congr_on_component {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (pool pool' : V → ℝ) (m m' : G.ProdFun) (R : V)
    (hγ : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      Condensation.charge G pool S q = Condensation.charge G pool' S q)
    (hmC : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, m S q = m' S q) :
    (∀ S ∈ Condensation.component G R,
        G.diversityChargedLfp pool m S = G.diversityChargedLfp pool' m' S) ∧
    (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows pool m S q = G.diversityRows pool' m' S q) ∧
    (∀ S ∈ Condensation.component G R, ∀ T,
      G.diversityMean pool m S T = G.diversityMean pool' m' S T) := by
  exact G.diversityPricing_congr_on_component hγ hmC

/-! ### IV.2 — the entry ticket: positivity under admissibility -/

/-- **E-IV-2(a)** (IV.2 (a)). Let `G` be productive and
`m` a share vector. There is exactly one Diversity export vector at `m`; it is the object
`G.diversityExportVectorAt m`; it is `≥ 1` everywhere, each value a genuine diversity (the entropy
family of the cut law is summable); hence the charge at it lies in `(0,1]` at every production of
`G`, active or not, and its least charge is positive. The program's export vector is the one at `m =
𝟙`: `eff_D = G.diversityExportVector`, `γ_D = G.diversityCharge` (definitionally the case `m =
G.equalShares`).

Reading: one theorem at every share vector covers the program's export vector (`m = 𝟙`) and the one
at any other share vector.
Reading: "its least charge `γ_{D,min}` is positive" is stated as a positive lower bound of the
charge on every production (no `Nonempty` instance is assumed for `leastCharge`).
Reading: productivity (with `n_R ≥ 1`) is the only hypothesis: no start, no reachability. -/
theorem diversityExportVectorAt_ticket {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∃! pool : V → ℝ, G.IsDiversityExportVector m pool) ∧
    G.IsDiversityExportVector m (G.diversityExportVectorAt m) ∧
    (∀ S, 1 ≤ G.diversityExportVectorAt m S) ∧
    (∀ S, Summable fun τ : G.Derivation S =>
      Real.negMulLog (τ.prob (G.diversityRows (G.diversityExportVectorAt m) m))) ∧
    (∀ R (p : G.Production R), 0 < G.diversityChargeAt m R p ∧ G.diversityChargeAt m R p ≤ 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), c ≤ G.diversityChargeAt m R p := by
  exact G.diversityExportVectorAt_ticket hG m hm

/-- **E-IV-2(b)** (IV.2 (b)). *What positivity uses.* The closure-size induction reads
productivity of the downward closure of each component and nothing else (not reachability, not
equal shares): on any skeleton with `n_R ≥ 1`, at every share vector `m` and every rule `R` whose
downward closure is productive, the export vector at `m` is a genuine diversity `≥ 1` at `R` and the
charge at it lies in `(0,1]` on every production of `R`.

Reading: "what the proof reads" is stated as the local form of (a): the skeleton is not assumed
productive; only the downward closure of `R` is. The fixed-point clause of (a) is global and is
not localised. -/
theorem diversityExportVectorAt_local_ticket {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V)
    (hR : ∀ S ∈ Condensation.downClosure G R, G.IsProductive S) :
    1 ≤ G.diversityExportVectorAt m R ∧
    Summable (fun τ : G.Derivation R =>
      Real.negMulLog (τ.prob (G.diversityRows (G.diversityExportVectorAt m) m))) ∧
    ∀ p : G.Production R, 0 < G.diversityChargeAt m R p ∧ G.diversityChargeAt m R p ≤ 1 := by
  exact G.diversityExportVectorAt_local_ticket m hm R hR

/-- **E-IV-2(c)** (IV.2 (c)). On a productive skeleton, `γ_D(p) = 1` iff for every rule
`S` that `p` references outside `C(R)`, every rule reachable from `S` (`S` included) has exactly
one production.

Reading: stated at the charge `γ_D`, the one at equal shares. -/
theorem diversityCharge_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V) (p : G.Production R) :
    G.diversityCharge R p = 1 ↔
      ∀ S, S ∉ Condensation.component G R → G.mult R p S ≠ 0 →
        ∀ T ∈ Condensation.downClosure G S, G.n T = 1 := by
  exact G.diversityCharge_eq_one_iff hG R p

/-- **E-IV-2(d)** (IV.2 (d); WITNESS that productivity is necessary). If a rule `S` is not
productive, no share vector prices the closure of `S`: on the skeleton restricted to the rules
reachable from `S`, no positive charge and no share vector has a nonnegative fixed point; so
`eff(S)` and the charge of every production that references `S` from another component are
undefined.

Reading: "no share vector prices the closure" is stated at every positive charge (the charge that
would price it is itself undefined); the closure is `G.precondition S`; where `S` stands in the
condensation is not needed and is not assumed.
Reading: "undefined" is the non-existence of the pricing; no Lean object is said to be junk. -/
theorem not_exists_isNonnegFixedPoint_of_not_isProductive {V : Type*} [Fintype V] (G : Skeleton V)
    (S : V)
    (hS : ¬ G.IsProductive S) (γ m : (G.precondition S).ProdFun)
    (hγ : (G.precondition S).IsPositiveCharge γ) (hm : (G.precondition S).IsShareVector m) :
    ¬ ∃ Γ, (G.precondition S).IsNonnegFixedPoint γ m Γ := by
  exact Skeleton.not_exists_isNonnegFixedPoint_of_not_isProductive hγ hm
    (G.not_isProductive_precondition_of_not_isProductive S .refl hS)

/-- **E-IV-2(e)** (IV.2 (e); WITNESS that the logarithm of the variety is not a charge). The
logarithmic variety `υ(p) = −ln γ_D(p)` is `≥ 0` everywhere and vanishes on every production of
every component that references nothing outside; so it is not positive on every active production.

Reading: `υ` is `G.diversityLogVariety`, the library `fun R p => −ln (γ_D R p)`.
Reading: "not positive on every active production" is `¬ G.IsActiveCharge s υ` at every start `s`
at which `G` is preconditioned (so that every production is active); the clause is about
the productions of a bottom component of the condensation, which preconditioning makes active. -/
theorem not_isActiveCharge_diversityLogVariety_of_productive {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hG : G.Productive) :
    (∀ R (p : G.Production R), 0 ≤ G.diversityLogVariety R p) ∧
    (∀ R, (∀ S ∈ Condensation.component G R, ∀ q : G.Production S, ∀ T ∉ Condensation.component G R,
        G.mult S q T = 0) →
      ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, G.diversityLogVariety S q = 0) ∧
    ∀ s : V, G.IsPreconditioned s → ¬ G.IsActiveCharge s G.diversityLogVariety := by
  exact ⟨G.diversityLogVariety_nonneg hG,
    fun _ h => G.diversityLogVariety_eq_zero_of_isolated h,
    fun _ hs => G.not_isActiveCharge_diversityLogVariety hs⟩

/-- **E-IV-2(f)** (IV.2 (f), IV.D12). *Registration.* The Diversity family
`diversityFamily V` charges `γ_D` on every skeleton and holds the entry ticket of the cost-family
contract; its charge is positive on every production of every skeleton whatsoever, so it admits
every preconditioned, productive skeleton. Registration adds no hypothesis.

Reading: the entry ticket is the contract's skeleton ticket `CostFamily.HasSkeletonTicket` (I.D4,
I.8(b)); "admits every productive preconditioned skeleton" is also stated in its unconditional
form, which adds nothing to preconditioned and productive.
Reading: the family's charge is `γ_D` by definition; the second conjunct says so. -/
theorem diversityFamily_hasSkeletonTicket_charge_pos (V : Type*) [Fintype V] [DecidableEq V] :
    (diversityFamily V).HasSkeletonTicket ∧
    (∀ G : Skeleton V, (diversityFamily V).charge G = G.diversityCharge) ∧
    (∀ (G : Skeleton V) (R : V) (p : G.Production R), 0 < (diversityFamily V).charge G R p) ∧
    ∀ (G : Skeleton V) (s : V), G.IsPreconditioned s → G.Productive →
      G.IsAdmissibleGrammar s ((diversityFamily V).charge G) := by
  exact ⟨diversityFamily_hasSkeletonTicket V, diversityFamily_charge V,
    fun G R p => G.diversityCharge_pos R p,
    fun G _ hpre hprod =>
      (diversityFamily_hasSkeletonTicket V).isAdmissibleGrammar hpre hprod⟩

universe w

/-- **E-IV-2(f), merge invariance** (IV.2 (f); I.D4 "merge invariant"). The Diversity
family is merge invariant: for every merge of a skeleton `G` onto `G'` fusing no components,
between skeletons that are productive, on any two types of rules, the Diversity charge
of each production of `G` is the Diversity charge of its image (`γ_D = γ'_D ∘ π`).

Reading: the family is read on every type of rules, `UniformCostFamily.diversity`, and the clause
is the contract's predicate `UniformCostFamily.IsMergeInvariant`: a merge (I.D4: surjective rule
map `π`, the start alone over the start, at each rule a bijection of productions onto those of
`π R` keeping the production data and relabelling references one by one) is
`G.SkeletonMerge G' s s'`; "fuses no components" is `SkeletonMerge.FusesNoComponents`; "skeletons
that are productive" is `Productive` on both. Tokens are not part of a
skeleton. Types of rules range over one universe, as `UniformCostFamily` does. The program's charge
`γ_D` is the charge at equal shares, so "corresponding shares" is automatic. -/
theorem diversity_isMergeInvariant : UniformCostFamily.diversity.{w}.IsMergeInvariant := by
  exact UniformCostFamily.diversity_isMergeInvariant

/-- **E-IV-2(f), the registration in full** (IV.2 (f); I.D4 "clauses of the contract", I.8(b)). The
Diversity family satisfies the cost-family contract: it holds the
skeleton ticket on every type of rules (IV.2(a), `diversityFamily_hasSkeletonTicket_charge_pos`), it
is local (IV.3(f), `diversity_isLocal`), naming invariant (which follows from locality, I.D4) and
merge invariant (`diversity_isMergeInvariant`).

Reading: "registration" is the contract structure `UniformCostFamily.SatisfiesContract` of the
family on every type of rules, `UniformCostFamily.diversity`; its four fields are the ticket
(`HasSkeletonTickets`), `IsLocal`, `IsNamingInvariant`, `IsMergeInvariant`. The other contract
clauses (the charge at a structure change, the lift law, the base readout) are not fields of the
library structure. -/
theorem diversity_satisfiesContract : UniformCostFamily.diversity.{w}.SatisfiesContract := by
  exact UniformCostFamily.diversity_satisfiesContract

/-! ### IV.3 — the bottom-up solve (the Diversity instance of I.26) -/

/-- **E-IV-3(a)–(e)** (IV.3 (a)–(e)). At
every share vector `m` on a productive skeleton:
(a) *Triangular.* `eff_{pool,m}(R)` reads `pool` only at rules strictly below `C(R)`, which have
strictly smaller closure size.
(b) *One pass.* The lagged global iteration `pool_{k+1} = eff_{pool_k,m}` is exact at every rule of
closure size `≤ k` from pass `k` on, whatever the positive start; pass `|V|` is the Diversity export
vector at `m`; no order on components is chosen.
(c) *One solve.* `Γ̄` at that export vector is the unique positive solution of
`n_R/Γ̄(R) = Σ_p m_p/(γ_D^m(p) + inSum(p))` at every rule, acyclic and cyclic alike.
(d) Its cut law on `G` is strictly positive and subcritical.
(e) The exports of `C` are read from the solve of `C` alone:
`ln eff|_C = (I − M_C)^{-1}(ln N_walk + P·g − P·ln m)|_C`, so the pass needs no ledger solve on any
closure.

Reading: the bottom-up procedure "solve `C` at the charge read below, then read its exports" is
stated through its order-free form `G.exportIter m` (no order is ever chosen); "the export vector"
is `G.diversityExportVectorAt m`, whose uniqueness is E-IV-2(a).
Reading: (e) is the component-local ledger of IV.5(a) at the export vector, with `(I − M_C)^{-1}`
the Neumann solve of the block.

Kept, though the proof does not read it: that the start and the export vector are positive. An
export vector is a positive number at every rule, by definition. -/
theorem exportIter_eq_diversityExportVectorAt {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m) :
    -- (a)
    (∀ pool pool' : V → ℝ, (∀ S, 0 < pool S) → (∀ S, 0 < pool' S) → ∀ R,
      (∀ S, Condensation.StrictlyBelow G S R → pool S = pool' S) →
      G.exportMap m pool R = G.exportMap m pool' R) ∧
    (∀ R S, Condensation.StrictlyBelow G S R → Condensation.closureSize G S
        < Condensation.closureSize G R) ∧
    -- (b)
    (∀ pool₀ : V → ℝ, (∀ S, 0 < pool₀ S) → ∀ k j : ℕ, ∀ R, Condensation.closureSize G R ≤ k →
      k ≤ j → G.exportIter m pool₀ j R = G.diversityExportVectorAt m R) ∧
    (∀ pool₀ : V → ℝ, (∀ S, 0 < pool₀ S) →
      G.exportIter m pool₀ (Fintype.card V) = G.diversityExportVectorAt m) ∧
    G.IsDiversityExportVector m (G.diversityExportVectorAt m) ∧
    -- (c)
    (∀ R, 0 < G.diversityChargedLfp (G.diversityExportVectorAt m) m R) ∧
    (∀ R, (G.n R : ℝ) / G.diversityChargedLfp (G.diversityExportVectorAt m) m R =
      ∑ p : G.Production R, m R p / (G.diversityChargeAt m R p +
        Condensation.inSum G (G.diversityChargedLfp (G.diversityExportVectorAt m) m) R p)) ∧
    (∀ Γ : V → ℝ, (∀ R, 0 < Γ R) →
      (∀ R, (G.n R : ℝ) / Γ R =
        ∑ p : G.Production R, m R p / (G.diversityChargeAt m R p + Condensation.inSum G Γ R p)) →
      Γ = G.diversityChargedLfp (G.diversityExportVectorAt m) m) ∧
    -- (d)
    G.IsPositiveLaw (G.diversityRows (G.diversityExportVectorAt m) m) ∧
    G.IsSubcriticalLaw (G.diversityRows (G.diversityExportVectorAt m) m) ∧
    -- (e)
    ∀ R, Real.log (G.diversityExportVectorAt m R) =
      ((G.diversityMean (G.diversityExportVectorAt m) m).blockOn (↑(Condensation.component G R) :
          Set V)
        |>.neumannSolve fun S =>
          Real.log (Condensation.walkCount G (G.diversityChargedLfp
              (G.diversityExportVectorAt m) m) S) +
          ∑ q : G.Production S, G.diversityRows (G.diversityExportVectorAt m) m S q *
            G.stayGain (G.diversityExportVectorAt m) m S q -
          ∑ q : G.Production S, G.diversityRows (G.diversityExportVectorAt m) m S q * Real.log (m S
              q)) R
              := by
  exact ⟨fun pool pool' _ _ R h => G.exportMap_congr_of_eq_strictlyBelow m h, fun R S h =>
      Condensation.closureSize_lt_of_strictlyBelow G h, fun pool₀ _ k j R hk hkj =>
      G.exportIter_eq_diversityExportVectorAt_of_closureSize_le m pool₀ R hk hkj, fun pool₀ _ =>
      G.exportIter_card_eq_diversityExportVectorAt m pool₀,
          G.isDiversityExportVector_diversityExportVectorAt m,
      fun R => G.diversityChargedLfp_diversityExportVectorAt_pos hG hm R,
      G.n_div_diversityChargedLfp_eq_sum_inSum hG m hm, fun Γ hΓ h =>
      G.eq_diversityChargedLfp_diversityExportVectorAt_of_harmonic hm hΓ h,
      G.isPositiveLaw_diversityRows_diversityExportVectorAt hG hm,
      G.isSubcriticalLaw_diversityRows_diversityExportVectorAt hG hm,
      G.log_diversityExportVectorAt_eq_neumannSolve hG m hm⟩

/-- **E-IV-3(f)** (IV.3 (f); the Diversity instance of I.D4 locality and I.8(d)). *Locality.* The
Diversity charge on the productions of the component `C` of `R`, and of every rule reachable from
`R`, is computed from the sub-skeleton reachable from `R` alone: two productive skeletons agreeing
there carry the same Diversity charge there, at every share vector `m`.

Reading: "two productive skeletons agreeing on the sub-skeleton reachable from `C`" (I.8(d)) is
`a : G.ReachAgreement G' R R'` with `G : Skeleton V`, `G' : Skeleton V'` on possibly DIFFERENT types
of rules (I.8(d): the rules outside may differ in number as in content); `R` is any rule of `C`
(every rule of `C` reaches the whole reachable sub-skeleton of `C`, and conversely), and the
agreement transports multiplicities and the surcharge field. Both skeletons carry the standing
Chapter IV hypothesis (`Productive`). Reading: "at every share vector `m`" is the share-indexed
charge `G.diversityChargeAt m` (the charge at the Diversity export vector at `m`), with `m'` a share
vector on `G'`; "the same shares on `C`" (I.8(d)) is read as agreement of `m` and `m'` on every
production of every rule reachable from `R`, through the agreement — the charge on `C` reads the
exports strictly below, which read the shares there. Nothing is asked of the shares off the
reachable part. Reading: "the same Diversity charge on `C`" is stated at `R` through `a.rootEquiv`
and at every rule `S` reachable from `R`, the rules of `C(R)` among them, through
`a.productionEquiv`. The program's charge `γ_D` is the case `m = G.equalShares`,
`m' = G'.equalShares` (see `diversity_isLocal`). -/
theorem diversityChargeAt_local {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] (G : Skeleton V) (G' : Skeleton V')
    (hG : G.Productive) (hG' : G'.Productive)
    (R : V) (R' : V') (a : G.ReachAgreement G' R R')
    (m : G.ProdFun) (m' : G'.ProdFun) (hm : G.IsShareVector m) (hm' : G'.IsShareVector m')
    (hmagree : ∀ (S : {S : V // G.Reach R S}) (p : G.Production S.1),
      m' (a.ruleEquiv S).1 (a.productionEquiv S p) = m S.1 p) :
    (∀ p : G.Production R, G'.diversityChargeAt m' R' (a.rootEquiv p) = G.diversityChargeAt m R p) ∧
    ∀ (S : V) (hS : G.Reach R S), ∀ p : G.Production S,
      G'.diversityChargeAt m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
        G.diversityChargeAt m S p := by
  exact Skeleton.diversityChargeAt_local G G' hG hG' R R' a m m' hm hm' hmagree

universe u

/-- **E-IV-3(f), family form** (IV.3 (f), IV.D12; I.D4 "local"). The registered Diversity family,
read on every type of rules (`UniformCostFamily.diversity`), is local in the sense of I.D4: among
skeletons passing the charge-free admissibility clauses (productive), two skeletons
agreeing from `R` and `R'` carry the same charge on corresponding productions of `R` and `R'`.

Reading: the frozen-charge case (`γ_D`, equal shares) of `diversityChargeAt_local`, stated as the
contract's predicate `UniformCostFamily.IsLocal`, whose hypothesis on both skeletons is exactly
`Productive`; types of rules range over one universe, as `UniformCostFamily` does. -/
theorem diversity_isLocal : UniformCostFamily.diversity.{u}.IsLocal := by
  exact UniformCostFamily.diversity_isLocal

/-- **E-IV-3(g), the assembled route inhabited** (IV.3(g)). The Diversity family is
component-supplied (I.D4) by a supplier given by a formula in the state it is handed. Its shares are
equal shares on every skeleton. Handed any state `x` of the cut skeleton, the supplier is the charge
read from the lagged export pass: start at the all-ones export vector; a pass takes the export
vector `pool` to the diversity, rule by rule, of the rows that the pricing-output formula gives at
the charge read from `pool`, at equal shares and at `x`; after `|V|` passes, read the charge. Its
local ticket holds. On a skeleton, at a rule whose lower part is productive, the assembled supplied
charge lies in `(0, 1]` on every production of the rule.

Reading: an existential over the supply, so that the statement names no new definition; the supplier
is built in the library. A supply that returns the family's charge whatever `x` is always exists;
clause (ii), the formula above for every `x`, is what says more. It holds at every `x`, also where
`x` is not positive or no fixed point and the rows are no law. No clause gives a skeleton with two
`x` whose supplied charges differ, since there is none when `V` has fewer than two rules: nothing
then lies outside a component, and every charge is `1`. Reading below is the field `S.readsBelow`.
"The assembled pass returns exactly `γ_D`" needs no clause: it is the field `S.charge_eq` with
`diversityFamily_charge`.
Reading: (iii) `S.HasLocalTicket` alone is weak: its positivity rests on the diversity being an
exponential (the entropy family's junk value `1` off summability keeps it positive), and it follows
from `diversityFamily_hasSkeletonTicket`. The real local content is (iv), the bound `(0, 1]`. "The
lower part is productive" is read as every rule strictly below `R` being productive
(`G.IsProductive`); `R`'s own component is not asked to be productive, and the whole skeleton is not
asked to be productive or preconditioned. -/
theorem diversityFamily_exists_componentSupply {V : Type*} [Fintype V] [DecidableEq V] :
    ∃ S : (diversityFamily V).ComponentSupply,
      -- (i)
      (∀ G : Skeleton V, S.shares G = G.equalShares) ∧
      -- (ii)
      (∀ (G : Skeleton V) (x : V → ℝ) (R : V) (p : G.Production R),
        S.supply G x R p = Condensation.charge G
          ((fun pool T => G.derivationDiversity ((Condensation.cutGraph G).pricingOutput
              (Condensation.charge G pool) G.equalShares x) T)^[Fintype.card V] fun _ => 1) R p) ∧
      -- (iii)
      S.HasLocalTicket ∧
      -- (iv)
      ∀ G : Skeleton V, ∀ R : V,
        (∀ T, Condensation.StrictlyBelow G T R → G.IsProductive T) → ∀ p : G.Production R,
          0 < G.suppliedCharge (S.supply G) (S.shares G) R p ∧
            G.suppliedCharge (S.supply G) (S.shares G) R p ≤ 1 := by
  exact ⟨diversityComponentSupply V, fun G => diversityComponentSupply_shares V G, fun G x R p =>
      diversityComponentSupply_supply V G x R p, diversityComponentSupply_hasLocalTicket V, fun G
      R hR p => suppliedCharge_diversityComponentSupply_mem_Ioc V G R hR p⟩

/-! ### IV.4 — the ledger in solved charges -/

/-- **E-IV-4(a), (b)** (IV.4 (a), (b); the family instance of II.9(a),(d) at the cut law). For every
export vector `pool` and share vector `m`:
(a) `ln eff(R) = ln N_walk(R) + Σ_p P(p|R) ln Γ̄_{pool,m}(p) − Σ_p P(p|R) ln m_p + Σ_S M(R,S) ln
eff(S)`, and `eff ≥ 1`; at `m = 𝟙` the share term vanishes.
(b) *Split at the component boundary:* `ln eff(R) = ln N_walk(R) + Σ_p P(p|R) g(p)
− Σ_p P(p|R) ln m_p + Σ_{S∈C(R)} M(R,S) ln eff(S) + Σ_{S∉C(R)} M(R,S) [ln eff(S) − ln pool(S)]`.

Reading: `eff` is `G.exportMap m pool`, the diversity of the cut law (II.D6 at II.D13); II.9 holds
at the cut law by the standing clause (i) of II.D13, which the module docstring of Chapter II
states.
Reading: `Σ_S` in (a) runs over all rules; the split of (b) separates that one sum. -/
theorem diversity_chargedLfpLedger {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    -- (a)
    (∀ R, Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p *
          Real.log (G.diversityProdCharge pool m R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S, G.diversityMean pool m R S * Real.log (G.exportMap m pool S)) ∧
    (∀ R, 1 ≤ G.exportMap m pool R) ∧
    (m = G.equalShares → ∀ R,
      ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) = 0) ∧
    -- (b)
    ∀ R, Real.log (G.exportMap m pool R) =
      Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) R) +
        ∑ p : G.Production R, G.diversityRows pool m R p * G.stayGain pool m R p -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool m R S * Real.log (G.exportMap m pool S) +
        ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
          (Real.log (G.exportMap m pool S) - Real.log (pool S)) := by
  exact G.diversity_chargedLfpLedger hG pool hpool m hm

/-! ### IV.5 — the component-local ledger at a Diversity export vector -/

/-- **E-IV-5(a), (b)** (IV.5 (a), (b)). Let `pool` be the Diversity
export vector at the share vector `m`, `eff = eff_{pool,m}`.
(a) The mismatch term `Σ_{S∉C(R)} M(R,S)[ln eff(S) − ln pool(S)]` vanishes, and on every component
`ln eff|_C = (I − M_C)^{-1}(ln N_walk + P·g − P·ln m)|_C`: the exports of a component are read from
its own solve and shares alone.
(b) At an all-exit rule `R`: `eff(R) = N_walk(R)·exp(−Σ_p P(p|R) ln m_p)` with
`N_walk(R) = Σ_p m_p below(p)`; at `m = 𝟙`, `eff(R) = N_walk(R) = Σ_p Π_S eff(S)^{c_p(S)}`.

Reading: "Let `pool` be the Diversity export vector at `m`" is the predicate
`G.IsDiversityExportVector m pool` (unique by E-IV-2(a)); `eff` is `G.exportMap m pool`.
Reading: the IV.4(b) split identity is E-IV-4; the mismatch term here is stated as the sum it
names. `(I − M_C)^{-1}` is the Neumann solve of the block on `C(R)`. -/
theorem exportVector_componentLedger {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m)
    (pool : V → ℝ) (hpool : G.IsDiversityExportVector m pool) :
    -- (a)
    (∀ R, ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean pool m R S *
      (Real.log (G.exportMap m pool S) - Real.log (pool S)) = 0) ∧
    (∀ R, Real.log (G.exportMap m pool R) =
      ((G.diversityMean pool m).blockOn (↑(Condensation.component G R) : Set V)
        |>.neumannSolve fun S =>
          Real.log (Condensation.walkCount G (G.diversityChargedLfp pool m) S) +
          ∑ q : G.Production S, G.diversityRows pool m S q * G.stayGain pool m S q -
          ∑ q : G.Production S, G.diversityRows pool m S q * Real.log (m S q)) R) ∧
    -- (b)
    ∀ R, Condensation.IsAllExit G R →
      G.exportMap m pool R = Condensation.walkCount G (G.diversityChargedLfp pool m) R *
        Real.exp (-∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p)) ∧
      Condensation.walkCount G (G.diversityChargedLfp pool m) R =
        ∑ p : G.Production R, m R p * Condensation.below G pool R p ∧
      (m = G.equalShares →
        G.exportMap m pool R = Condensation.walkCount G (G.diversityChargedLfp pool m) R ∧
        Condensation.walkCount G (G.diversityChargedLfp pool m) R =
          ∑ p : G.Production R, ∏ S, G.exportMap m pool S ^ G.mult R p S) := by
  exact Skeleton.exportVector_componentLedger G hG m hm pool hpool

/-- **E-IV-5(c)** (IV.5 (c)). At `m = 𝟙`, at every rule `R` of a cyclic component:
`ln eff(R) − ln N_walk(R) = (P·g)(R) + (M_C ln eff)(R) > 0` — the walk count is strictly below the
diversity.

Reading: `pool` is a Diversity export vector at `𝟙` (the predicate), `eff = eff_{pool,𝟙}`;
`(M_C ln eff)(R) = Σ_{S∈C(R)} M(R,S) ln eff(S)`. -/
theorem exportVector_cyclic_ledger {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ)
    (hpool : G.IsDiversityExportVector G.equalShares pool) (R : V)
    (hR : ¬ Condensation.IsAcyclicComponent G R) :
    Real.log (G.exportMap G.equalShares pool R) -
        Real.log (Condensation.walkCount G (G.diversityChargedLfp pool G.equalShares) R) =
      ∑ p : G.Production R, G.diversityRows pool G.equalShares R p * G.stayGain pool G.equalShares R
          p +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool G.equalShares R S * Real.log (G.exportMap G.equalShares pool S) ∧
    0 < ∑ p : G.Production R, G.diversityRows pool G.equalShares R p *
          G.stayGain pool G.equalShares R p +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean pool G.equalShares R S * Real.log (G.exportMap G.equalShares pool S) := by
  exact Skeleton.exportVector_cyclic_ledger G hG pool hpool R hR

/-- **E-IV-5(d)** (IV.5 (d)). *Frozen charge at other shares.* At `γ_D` and every production
function `m`, the mismatch term `Σ_{S∉C(R)} M(R,S)[ln eff_m(S) − ln eff_D(S)]` (`eff_m` the
diversity of the cut law at `(γ_D, m)`) vanishes at `R` when the shares of every rule strictly below
`C(R)` that `R` reaches are equal.

Reading: at `m = 𝟙` the statement is (a); "equal shares" on a rule is `m ≡ 1` there; the rules
strictly below `C(R)` that `R` reaches are `Condensation.StrictlyBelow G S R`.
Reading: the exact set of production functions at which the term vanishes is not stated.

Widened: productivity and the share-vector condition on
`m` are not read. -/
theorem mismatch_diversityExportVector_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (m : G.ProdFun) (R : V)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q = 1) :
    ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean G.diversityExportVector m R S *
      (Real.log (G.exportMap m G.diversityExportVector S) - Real.log (G.diversityExportVector S))
          = 0 := by
  exact Skeleton.mismatch_diversityExportVector_eq_zero G m R hbelow

/-! ### IV.6, IV.7 — exit balancing -/

/-- **E-IV-6(a)–(c)** (IV.6 (a)–(c)). For every export vector `pool`, share
vector `m` and rule `R`:
(a) at an exit `p`, `Γ̄_{pool,m}(p) = γ_pool(p)` and `P(p|R) = m_p Γ̄_{pool,m}(R) below(p)/n_R`; two
exits stand in the ratio `P(p|R)/P(p′|R) = (m_p/m_{p′})·below(p)/below(p′)`;
(b) at a stay, plain or mixed,
`P(p|R)/below(p) = (m_p Γ̄_{pool,m}(R)/n_R)·e^{−g(p)} < m_p Γ̄_{pool,m}(R)/n_R`;
(c) hence two exits are priced in the ratio of the varieties they commit to iff their shares are
equal; the shares of stays (indeed every share but those of the two exits) do not enter. The
component of `R` may be acyclic, linear or branching, `ρ < 1` is not assumed (it holds, E-IV-1(d)),
and the export vector need not be a count of derivations or a diversity.

Reading: "the shares of stays do not enter" is stated as: any share vector `m'` agreeing with `m`
at the two exits gives the same exit ratio.
Reading: a difference between the exit shares multiplies the ratio by the share ratio, the factor
`m_p/m_{p′}` in the formula of (a). -/
theorem diversity_exitBalancing {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) :
    -- (a)
    (∀ p : G.Production R, Condensation.IsExit G R p →
      G.diversityProdCharge pool m R p = Condensation.charge G pool R p ∧
      G.diversityRows pool m R p =
        m R p * G.diversityChargedLfp pool m R * Condensation.below G pool R p / G.n R) ∧
    (∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
      G.diversityRows pool m R p / G.diversityRows pool m R p' =
        (m R p / m R p') * (Condensation.below G pool R p / Condensation.below G pool R p')) ∧
    -- (b)
    (∀ p : G.Production R, Condensation.IsStay G R p →
      G.diversityRows pool m R p / Condensation.below G pool R p =
        (m R p * G.diversityChargedLfp pool m R / G.n R) * Real.exp (-G.stayGain pool m R p) ∧
      G.diversityRows pool m R p / Condensation.below G pool R p <
        m R p * G.diversityChargedLfp pool m R / G.n R) ∧
    -- (c)
    (∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
      (G.diversityRows pool m R p / G.diversityRows pool m R p' =
          Condensation.below G pool R p / Condensation.below G pool R p' ↔ m R p = m R p')) ∧
    ∀ m' : G.ProdFun, G.IsShareVector m' → ∀ p p' : G.Production R, Condensation.IsExit G R p →
      Condensation.IsExit G R p' → m' R p = m R p → m' R p' = m R p' →
      G.diversityRows pool m' R p / G.diversityRows pool m' R p' =
        G.diversityRows pool m R p / G.diversityRows pool m R p' := by
  exact Skeleton.diversity_exitBalancing G hG pool hpool m hm R

/-- **E-IV-7(a)** (IV.7 (a)). *At the base.* For every rule `R`
and exits `p, p′`: `P_D(p|R)/P_D(p′|R) = Π_S eff_D(S)^{c_p(S)} / Π_S eff_D(S)^{c_{p′}(S)}`, with
`eff_D(S)` the diversity of the base law from `S` — at every rule of every component, at every
depth at once.

Reading: `eff_D(S)` is `G.derivationDiversity G.diversityBase.rows S`, the diversity of the base
law, not the export-vector object. -/
theorem diversityBase_rows_div_of_isExit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V) (p p' : G.Production R)
    (hp : Condensation.IsExit G R p) (hp' : Condensation.IsExit G R p') :
    G.diversityBase.rows R p / G.diversityBase.rows R p' =
      (∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p S) /
        ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p' S := by
  exact G.diversityBase_rows_div_of_isExit hG hp hp'

/-- **E-IV-7(b)** (IV.7(b)). *Frozen charge.* At `γ_D` and any share vector `m`, for exits `p, p′`
of `R`: the ratio of the exits' probabilities is the ratio of `Π_S eff_D(S)^{c_p(S)}` times
`m_p/m_{p′}` (so exactly the `eff_D` ratio when the exit shares of `R` are equal, whatever `m` does
elsewhere); and when the exit shares of `R` are equal it equals the ratio of the cut law's own
diversities `eff_m` iff `Π_S (eff_m(S)/eff_D(S))^{c_p(S) − c_{p′}(S)} = 1`.

Reading: `eff_D(S)` is the diversity of the base law; `eff_m(S)` the diversity of the cut law at
`(γ_D, m)`; the integer exponent is a `zpow`.
Reading: that the exit shares of `R` are equal is assumed only where it is used: the ratio formula
holds at every share vector and carries the share ratio, and the comparison with `eff_m` is stated
at equal exit shares. -/
theorem diversityRows_div_of_isExit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m)
    (R : V) (p p' : G.Production R) (hp : Condensation.IsExit G R p)
    (hp' : Condensation.IsExit G R p') :
    G.diversityRows G.diversityExportVector m R p / G.diversityRows G.diversityExportVector m R p' =
      (m R p / m R p') *
        ((∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p S) /
          ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p' S) ∧
    ((∀ q q' : G.Production R, Condensation.IsExit G R q → Condensation.IsExit G R q' →
        m R q = m R q') →
      (G.diversityRows G.diversityExportVector m R p / G.diversityRows G.diversityExportVector m R
          p' =
          (∏ S, G.derivationDiversity (G.diversityRows G.diversityExportVector m) S ^ G.mult R p S)
              /
            ∏ S, G.derivationDiversity (G.diversityRows G.diversityExportVector m) S ^ G.mult R p' S
                ↔
        ∏ S, (G.derivationDiversity (G.diversityRows G.diversityExportVector m) S /
            G.derivationDiversity G.diversityBase.rows S) ^
          ((G.mult R p S : ℤ) - (G.mult R p' S : ℤ)) = 1)) := by
  exact ⟨G.diversityRows_div_of_isExit_eq_share_mul_prod hG hm.1 hp hp',
    fun heq => G.diversityRows_div_eq_drawn_iff hG hm.1 hp hp' heq⟩

/-! ### IV.8 — the concession: why stays are not ratio-priced -/

/-- **E-IV-8(a)** (IV.8 (a); WITNESS). On a rule `R` with exactly two productions — an exit `p` with
`below = 1`, and a stay `q` referencing `R` itself with multiplicity `k ≥ 2` and `below = B ≥ 1` —
any proper row with stay/exit ratio `B` has `M(R,R) = kB/(B+1) ≥ 1`; every pricing output at every
positive charge and share vector is subcritical, so no pricing has that ratio.
Reading: "a rule with exactly two productions" is two distinct productions exhausting `out(R)`; "the
exit does not reference `R`" is `c_p(R) = 0`. The statement is made for every ratio `B ≥ 1` and
every `p` not referencing `R`, with no export vector in it: the case above is `B = below(q)` with
`p` an exit of `below = 1`.
Reading: "every pricing output at every charge and share vector" is the chart `G.chart γ m` of any
skeleton at any positive charge and share vector — the cut skeleton of the Diversity pricing is one
such skeleton, so the clause covers it. -/
theorem chart_stay_div_exit_ne_supercritical {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive)
    (R : V) (p q : G.Production R) (hpq : p ≠ q) (hall : ∀ r : G.Production R, r = p ∨ r = q)
    (hpR : G.mult R p R = 0) (k : ℕ) (hk : 2 ≤ k) (hmult : G.mult R q R = k)
    (B : ℝ) (hB : 1 ≤ B) :
    (∀ Q : G.ProdFun, G.IsProperLaw Q → Q R q / Q R p = B →
      G.meanMatrix Q R R = k * B / (B + 1) ∧ 1 ≤ k * B / (B + 1)) ∧
    ∀ γ m : G.ProdFun, G.IsPositiveCharge γ → G.IsShareVector m →
      G.chart γ m R q / G.chart γ m R p ≠ B := by
  exact ⟨fun Q hQ hr => G.meanMatrix_self_eq_of_stay_div_exit hpq hall hpR hk hmult hB hQ hr,
    fun γ m hγ hm => G.chart_stay_div_exit_ne hG hpq hall hpR hk hmult hB hγ hm⟩

/-- **E-IV-8(b)** (IV.8 (b)). *Ceiling.* Two productions `p₁, p₂` of one rule, `p₂` a stay, with
equal in-component sums `I` and `below`-values `B₁, B₂` stand in the ratio
`(m₁/m₂)·B₁(1 + B₂ I)/(B₂(1 + B₁ I)) < (m₁/m₂)(1 + B₂ I)/(B₂ I)`, a bound independent of `B₁`; the
concession is zero between stays of equal `below` (the ratio is then the share ratio) and at every
exit (E-IV-6(a)).
Reading: `I` is `Condensation.inSum G Γ̄_{pool,m} R p` at the Diversity solved charges
`Γ̄_{pool,m} = G.diversityChargedLfp pool m`; the strict bound uses `I > 0`, which holds because
`p₂` is a stay. Then `p₁` is a stay too, since its in-component sum is the same `I`, so only `p₂` is
asked to be one. -/
theorem diversityRows_div_of_isStay_of_inSum_eq {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) (p₁ p₂ : G.Production R)
    (h₂ : Condensation.IsStay G R p₂) (I B₁ B₂ : ℝ)
    (hI₁ : Condensation.inSum G (G.diversityChargedLfp pool m) R p₁ = I)
    (hI₂ : Condensation.inSum G (G.diversityChargedLfp pool m) R p₂ = I)
    (hB₁ : Condensation.below G pool R p₁ = B₁) (hB₂ : Condensation.below G pool R p₂ = B₂) :
    G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ =
      (m R p₁ / m R p₂) * (B₁ * (1 + B₂ * I) / (B₂ * (1 + B₁ * I))) ∧
    G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ <
      (m R p₁ / m R p₂) * ((1 + B₂ * I) / (B₂ * I)) ∧
    (B₁ = B₂ → G.diversityRows pool m R p₁ / G.diversityRows pool m R p₂ = m R p₁ / m R p₂) := by
  exact G.diversityRows_div_of_isStay_of_inSum_eq hG hpool hm.1 h₂ hI₁ hI₂ hB₁ hB₂

/-! ### IV.9–IV.12 — maximality, and what the walk count counts -/

/-- **E-IV-9** (IV.9, the row clauses). Let `R` be all-exit, `pool` an export vector and `m` a share
vector. With `H_R` the Shannon entropy of the row `P(·|R)`: `H_R + Σ_p P(p|R) ln below(p) = ln Σ_p
m_p below(p) − Σ_p P(p|R) ln m_p ≤ ln Σ_p below(p)`, with equality iff `m ≡ 1` on `R`; the gap is
the divergence of `P(·|R)` from `below/Σ below`. The equal-share row is the unique maximiser of
`H + Σ Q ln below` over all strictly positive rows at `R`.

Reading: `H_R` is `Σ_p negMulLog P(p|R)` (II.D6: the Shannon entropy of the pricing row).
Reading: the maximiser clause quantifies over strictly positive proper rows `Q` at `R`; it is an
inequality about rows, not an operation on a law (every such row is the pricing output of a share
row, I.21/I.22); the equal-share row is `G.diversityRows pool G.equalShares` at `R`.
Reading: here the varieties below are held fixed. When the shares below vary too, E-IV-10(b) treats
a rule that is acyclic below and E-IV-12 a rule that reaches a cyclic component. -/
theorem diversity_allExit_maximality {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) (hR : Condensation.IsAllExit G R) :
    (∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R p)
            =
      Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) ∧
    Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) ≤
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) ∧
    (Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) =
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) ↔ ∀ p : G.Production R, m R p
          = 1) ∧
    Real.log (∑ p : G.Production R, Condensation.below G pool R p) -
        ((∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
          ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R
              p)) =
      ∑ p : G.Production R, G.diversityRows pool m R p *
        Real.log (G.diversityRows pool m R p /
          (Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool R q)) ∧
    ∀ Q : G.Production R → ℝ, (∀ p, 0 < Q p) → ∑ p, Q p = 1 →
      (∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) ≤
        (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
          ∑ p, G.diversityRows pool G.equalShares R p * Real.log (Condensation.below G pool R p) ∧
      ((∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) =
          (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
            ∑ p, G.diversityRows pool G.equalShares R p *
              Real.log (Condensation.below G pool R p) →
        ∀ p, Q p = G.diversityRows pool G.equalShares R p) := by
  exact G.diversity_allExit_maximality hG pool hpool m hm R hR

/-- **E-IV-9(field)** (IV.9, last sentence). At the Diversity export vector, with the
exports below held, the diversity at an all-exit rule `R` satisfies `eff(R) ≤ Σ_p below(p)`, with
equality iff `m ≡ 1` on `R`.

Reading: "the exports below held" is a share vector equal to `𝟙` at every rule other than `R`,
priced at the frozen export vector `eff_D`; `eff(R)` is the diversity of that cut law from `R`. -/
theorem exportMap_diversityExportVector_le_of_isAllExit {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m) (R : V)
    (hR : Condensation.IsAllExit G R) (hoff : ∀ S, S ≠ R → ∀ q : G.Production S, m S q = 1) :
    G.exportMap m G.diversityExportVector R ≤ ∑ p : G.Production R, Condensation.below G
        G.diversityExportVector R
        p ∧
    (G.exportMap m G.diversityExportVector R = ∑ p : G.Production R, Condensation.below G
        G.diversityExportVector
        R p ↔
      ∀ p : G.Production R, m R p = 1) := by
  exact G.exportMap_diversityExportVector_le_of_isAllExit hG m hm R hR hoff

/-- **E-IV-10(a), (b)** (IV.10 (a), (b), with IV.17 (d)). Let `R` be acyclic below. (a) `Der(R)` is
finite; at the base, at every rule `T` reachable from `R`: `eff_D(T) = N_walk,D(T) = |Der(T)|`,
`Γ̄_D(T) = n_T/|Der(T)|`, `P_D(p|T)` is the fraction of `Der(T)` rooted at `p`, and the base law
from `R` is uniform on `Der(R)`. (b) Over all share vectors (at `γ_D`), `eff_m(R) ≤ |Der(R)|`, with
equality iff `m ≡ 1` at every rule reachable from `R`.

Reading: finiteness of `Der(R)` (IV.D8's parenthesis) is asserted so that `Nat.card` is not its
junk `0`; "rooted at `p`" is `∃ ch, τ = .node p ch`; "uniform" is `P_D(τ) = 1/|Der(R)|` for every
derivation; `eff_D(T)` is the export vector `G.diversityExportVector T`. -/
theorem diversity_acyclicBelow_maximality {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    -- (a)
    Finite (G.Derivation R) ∧
    (∀ T ∈ Condensation.downClosure G R,
      G.diversityExportVector T = Condensation.walkCount G G.diversityBase.solvedCharge T ∧
      Condensation.walkCount G G.diversityBase.solvedCharge T = Nat.card (G.Derivation T) ∧
      G.diversityBase.solvedCharge T = (G.n T : ℝ) / Nat.card (G.Derivation T) ∧
      ∀ p : G.Production T, G.diversityBase.rows T p =
        (Nat.card {τ : G.Derivation T // ∃ ch, τ = .node p ch} : ℝ) /
          Nat.card (G.Derivation T)) ∧
    (∀ τ : G.Derivation R, τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation R)) ∧
    -- (b)
    ∀ m : G.ProdFun, G.IsShareVector m →
      G.exportMap m G.diversityExportVector R ≤ Nat.card (G.Derivation R) ∧
      (G.exportMap m G.diversityExportVector R = Nat.card (G.Derivation R) ↔
        ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, m T p = 1) := by
  exact PricedGrammars.Skeleton.diversity_acyclicBelow_maximality G hG R hR

/-- **E-IV-10(c)** (IV.10 (c)). *Converse.* If some rule reachable from `R` lies in a cyclic
component, `Der(R)` is infinite, `eff_D(R)` is finite, no uniform law on `Der(R)` exists, and the
min-entropy floor `eff_∞(R)` lies strictly below `eff_D(R)` (II.12(a)).

Reading: "`eff_D(R)` finite" is summability of the entropy family of the base law from `R`; "no
uniform law" is the absence of a probability mass function on `Der(R)` constant on it; the floor
is `G.maxDiversity G.diversityBase.rows R` (in `ℝ≥0∞`) against the export vector's value. -/
theorem diversity_not_acyclicBelow_converse {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V)
    (hR : ∃ T ∈ Condensation.downClosure G R, ¬ Condensation.IsAcyclicComponent G T) :
    Infinite (G.Derivation R) ∧
    Summable (fun τ : G.Derivation R => Real.negMulLog (τ.prob G.diversityBase.rows)) ∧
    (¬ ∃ q : PMF (G.Derivation R), ∀ τ τ', q τ = q τ') ∧
    G.maxDiversity G.diversityBase.rows R < ENNReal.ofReal (G.diversityExportVector R) := by
  exact PricedGrammars.Skeleton.diversity_not_acyclicBelow_converse G hG R hR

/-- **E-IV-12** (IV.12(a), unboundedness). Let `C` be a cyclic component, `R` a rule, and let some
cycle of `C` start at an entry rule of `C` from `R` and use, at each of its rules, a production that
references `C` exactly once. At the frozen charge `γ_D`, over share vectors that agree with any
given share vector `m₀` outside `C`, `sup_m eff_m(R) = +∞` (not attained): no share vector maximises
variety on a cyclic part, and the base's value there is a concession (IV.8), not a maximum.

Reading: "those outside `C` held at any values" is agreement with an arbitrary share vector `m₀`
on the productions of every rule outside `C`; `sup = +∞` is unboundedness above (a real-valued
diversity cannot attain `+∞`, so "not attained" needs no separate clause).
Reading: the cycle is the periodic sequence `Q` with the productions `z` (`hstep`, `honce`); every
linear `C` that `R` reaches has one (`exists_linear_cycle`). The case of a branching `C` is
`exists_isShareVector_lt_exportMap_of_isBranchingComponent`, and
`exists_isShareVector_lt_exportMap_of_mem_cycComponents` (IV.12(b)′) covers every cyclic component
that `R` reaches.

Reading: that `R` reaches `C` is not a separate hypothesis: it follows from `Q 0` being an entry
rule of `C` from `R` (`hentry`). -/
theorem exists_isShareVector_lt_exportMap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (R : V) (m₀ : G.ProdFun)
    (hm₀ : G.IsShareVector m₀) (k : ℕ) (hk : 0 < k) (Q : ℕ → V)
    (z : ∀ S : V, G.Production S) (hper : ∀ i, Q (i + k) = Q i) (hQC : ∀ i, Q i ∈ C)
    (hentry : Q 0 ∈ Condensation.entryRules G C R)
    (hstep : ∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1)
    (honce : ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  exact DiversityDivergence.exists_isShareVector_lt_exportMap hG hC R hm₀ hk hper hQC
    hentry
      hstep
    honce

open Classical in
/-- **E-IV-12(a)** (IV.12 (a)). *Cycle arm.* Let `Q_0 → Q_1 → … → Q_k = Q_0` be a cycle of
the cyclic component `C` through an entry rule `Q_0` of `C` from `R`, using at each `Q_i` the
production `z(Q_i)`, which references `C` exactly once, at `Q_{i+1}`. Along the share mixture
`m^t := (1 − t)π_Z + t𝟙` on the rules of the cycle (`π_Z` putting the whole production count
`n_{Q_i}` on `z(Q_i)`), the other rules held at `m₀`, the diversity `eff_{m^t}(R)` at `γ_D` tends to
`+∞` as `t → 0⁺`.

Reading: the cycle is a `k`-periodic sequence `Q` with a production choice `z` read at the rules of
the cycle (so a rule met twice uses one production, as `π_Z` requires); "references `C` exactly
once (at `Q_{i+1}`)" is `c_{z(Q_i)}(Q_{i+1}) = 1` and `Σ_{S∈C} c_{z(Q_i)}(S) = 1`; the mixture is a
mixture of SHARE vectors (pricing coordinates), not of rows. -/
theorem tendsto_exportMap_atTop {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (R : V) (m₀ : G.ProdFun) (hm₀ : G.IsShareVector m₀) (k : ℕ) (hk : 0 < k) (Q : ℕ → V)
    (z : ∀ S : V, G.Production S) (hper : ∀ i, Q (i + k) = Q i) (hQC : ∀ i, Q i ∈ C)
    (hentry : Q 0 ∈ Condensation.entryRules G C R)
    (hstep : ∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1)
    (honce : ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1) :
    Tendsto
      (fun t : ℝ => G.exportMap
        (fun S q => if S ∈ Set.range Q then
            (1 - t) * (if q = z S then (G.n S : ℝ) else 0) + t
          else m₀ S q)
        G.diversityExportVector R)
      (𝓝[>] 0) atTop := by
  exact DiversityDivergence.tendsto_exportMap_atTop hG hC R hm₀ hk hper hQC hentry hstep
    honce

/-- **E-IV-12(a, linear)** (IV.12 (a), "in particular whenever `C` is linear"). If the
cyclic component `C` is linear and reachable from `R`, a cycle as in `tendsto_exportMap_atTop`
exists: a periodic sequence through an entry rule of `C` from `R` with a production choice
referencing `C` exactly once, at the next rule.

Reading: the statement gives the cycle and the productions, in the form `tendsto_exportMap_atTop`
takes them.

Widened: productivity of `G` is not read. -/
theorem exists_linear_cycle {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hlin : ∀ T ∈ C, Condensation.IsLinearComponent G T) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) :
    ∃ k : ℕ, 0 < k ∧ ∃ (Q : ℕ → V) (z : ∀ S : V, G.Production S),
      (∀ i, Q (i + k) = Q i) ∧ (∀ i, Q i ∈ C) ∧ Q 0 ∈ Condensation.entryRules G C R ∧
      (∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1) ∧
      ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1 := by
  exact DiversityDivergence.exists_linear_cycle G hC hlin R hreach

/-- **E-IV-12(b)′** (IV.12(b)′, clause (b)). *Branching arm.* Let the cyclic component `C` be
branching and reachable from `R`. At the frozen charge `γ_D`, over share vectors that agree with any
given share vector `m₀` outside `C`, `eff_m(R)` is unbounded above: no share vector maximises
variety on a branching cyclic part.

Reading: "`C` is branching" is `∃ T ∈ C, Condensation.IsBranchingComponent G T` (some production of
some rule of `C` keeps two or more occurrences inside `C`; the predicate reads the component of `T`,
which is `C`); "those outside `C` held" is agreement with an arbitrary share vector `m₀` on the
productions of every rule outside `C`; "along a sequence of share vectors" is stated as
unboundedness above (a sequence with `eff → ∞` exists iff the set of values is unbounded). -/
theorem exists_isShareVector_lt_exportMap_of_isBranchingComponent {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hbr : ∃ T ∈ C, Condensation.IsBranchingComponent G T) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) (m₀ : G.ProdFun)
    (hm₀ : G.IsShareVector m₀) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  exact DiversityDivergence.exists_isShareVector_lt_exportMap_of_isBranchingComponent hG hC
      hbr R
    hreach hm₀

/-- **E-IV-12(b)′, the unconditional head** (IV.12(b)′, the unconditional head). Let any cyclic
component `C` be reachable from `R`. At the frozen charge `γ_D`, over share vectors that agree with
any given share vector `m₀` outside `C`, `sup_m eff_m(R) = +∞` (not attained): no share vector
maximises variety on a cyclic part, and the base's value there is a concession (IV.8), not a
maximum.

Reading: no shape hypothesis on `C` — every cyclic component is linear or branching, and the head
covers both; "those outside `C` held at any values" is agreement with an arbitrary share vector
`m₀` on the productions of every rule outside `C`; `sup = +∞` is unboundedness above (a real-valued
diversity cannot attain `+∞`, so "not attained" needs no separate clause).
`exists_isShareVector_lt_exportMap` is the same conclusion under the cycle-arm hypotheses. -/
theorem exists_isShareVector_lt_exportMap_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hG : G.Productive) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (R : V) (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) (m₀ : G.ProdFun)
    (hm₀ : G.IsShareVector m₀) :
    ∀ B : ℝ, ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ S ∉ C, ∀ q : G.Production S, m S q = m₀ S q) ∧
      B < G.exportMap m G.diversityExportVector R := by
  exact DiversityDivergence.exists_isShareVector_lt_exportMap_of_mem_cycComponents hG hC R
      hreach
      hm₀

/-- WITNESS grammar of IV.12 (the linear component): `A → a⟨A⟩ | b` — one rule, production `0` the
stay (one occurrence of `A`), production `1` the exit. -/
abbrev stayExitGraph : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p = 0 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-12(witness, loop)** (IV.12, first witness). On `A → a⟨A⟩ | b`, at every share
vector (the frozen charge is `≡ 1`), `eff(A) = exp(h(P_st)/(1 − P_st))`, `P_st` the stay probability
and `h` the binary entropy; it is unbounded as the shares move to the stay face (stay share `2 − t`,
exit share `t`, `t → 0⁺`).

Reading: "unbounded as the shares move to the stay face" is stated along the share path
`(2 − t, t)`, `t → 0⁺`. -/
theorem witness_stayExitGraph_tendsto_exportMap_atTop :
    (∀ m : stayExitGraph.ProdFun, stayExitGraph.IsShareVector m →
      stayExitGraph.exportMap m stayExitGraph.diversityExportVector 0 =
        Real.exp (Real.binEntropy
            (stayExitGraph.diversityRows stayExitGraph.diversityExportVector m 0 0) /
          (1 - stayExitGraph.diversityRows stayExitGraph.diversityExportVector m 0
              0))) ∧
    Tendsto
      (fun t : ℝ => stayExitGraph.exportMap (fun _ q => if q = 0 then 2 - t else t)
        stayExitGraph.diversityExportVector 0)
      (𝓝[>] 0) atTop := by
  exact ⟨fun m hm => DiversityDivergence.stayExitGraph_isStayExit.exportMap_eq
      DiversityDivergence.stayExitGraph_productive
      stayExitGraph.diversityExportVector_pos hm,
          DiversityDivergence.stayExitGraph_tendsto_exportMap⟩

/-- WITNESS grammar of IV.12 (branching): `A → ⟨A⟩⟨A⟩ | a` — one rule, production `0` the stay
(two occurrences of `A`), production `1` the exit. -/
abbrev doubleStayExitGraph : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p = 0 then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-12(witness, branching)** (IV.12, second witness). On `A → ⟨A⟩⟨A⟩ | a` at exit
share `t ∈ (0,2)` (stay share `2 − t`): `Γ̄_D(A) = (1 + √(1 + 4t))/(2t)`; as `t → 0⁺` the exit
probability tends to `1/2`, the occupancy `occ_C(A) → ∞` and the row entropy tends to `ln 2`.

Reading: `Γ̄_D(A)` at shares is the solved charge of the pricing at the frozen charge and those
shares; the row entropy is the Shannon entropy of the row at `A`; `occ_C` is `componentOccupancy` on
`C(A)` of the mean matrix of the cut law. -/
theorem witness_doubleStayExitGraph_tendsto_componentOccupancy :
    (∀ t : ℝ, 0 < t → t < 2 →
      doubleStayExitGraph.diversityChargedLfp doubleStayExitGraph.diversityExportVector
          (fun _ q => if q = 0 then 2 - t else t) 0 =
        (1 + Real.sqrt (1 + 4 * t)) / (2 * t)) ∧
    Tendsto
      (fun t : ℝ => doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
        (fun _ q => if q = 0 then 2 - t else t) 0 1)
      (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto
      (fun t : ℝ => componentOccupancy
        (doubleStayExitGraph.diversityMean doubleStayExitGraph.diversityExportVector
          (fun _ q => if q = 0 then 2 - t else t))
        (Condensation.component doubleStayExitGraph 0) 0)
      (𝓝[>] 0) atTop ∧
    Tendsto
      (fun t : ℝ => ∑ q : doubleStayExitGraph.Production 0, Real.negMulLog
        (doubleStayExitGraph.diversityRows doubleStayExitGraph.diversityExportVector
          (fun _ q => if q = 0 then 2 - t else t) 0 q))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  exact ⟨fun t ht0 ht2 => DiversityDivergence.doubleStayExitGraph_chargedLfp ht0 ht2,
      DiversityDivergence.doubleStayExitGraph_tendsto_exit,
      DiversityDivergence.doubleStayExitGraph_tendsto_componentOccupancy,
      DiversityDivergence.doubleStayExitGraph_tendsto_rowEntropy⟩

/-! ### IV.13, IV.14 — shape facts -/

/-- **E-IV-13(a)** (IV.13 (a), base clauses). Let no cyclic component lie strictly below `C = C(R)`.
At the base every stay-free derivation from `R` has probability `Γ̄_D(R)/n_R`; at an acyclic `R`
every derivation is stay-free, and this is `1/|Der(R)|`.

Reading: the hypotheses read the stays and multiplicities of the skeleton in hand (`G` is
arbitrary, so a lifted skeleton is covered by reading the statement on its own base); "no cyclic
component strictly below" is `Condensation.IsAcyclicStrictlyBelow G R`; a derivation's probability
is `τ.prob` of the base rows. -/
theorem diversityBase_prob_of_isStayFree {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G R) :
    (∀ τ : G.Derivation R, G.IsStayFree τ →
      τ.prob G.diversityBase.rows = G.diversityBase.solvedCharge R / G.n R) ∧
    (Condensation.IsAcyclicComponent G R → ∀ τ : G.Derivation R,
      τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation R)) := by
  exact PricedGrammars.Skeleton.diversityBase_prob_of_isStayFree G hG R hbelow

/-- **E-IV-13(a, shares)** (IV.13 (a), share clause). Let no cyclic component lie strictly
below `C(R)`, and let `m` be a share vector equal (`≡ 1`) at every rule strictly below `C(R)`. At
`(γ_D, m)` every stay-free derivation from `R` with root exit `p` has probability
`m_p Γ̄(R)/n_R`; the stay-free derivations from `R` are equiprobable iff the exit shares of `R` are
equal.

Reading: "at shares `m` equal below `C`" is read at the frozen charge; "equal below" is `m ≡ 1` on
the rules strictly below `R`. -/
theorem diversityRows_prob_of_isStayFree_shares {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (R : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G R) (m : G.ProdFun) (hm : G.IsShareVector m)
    (hmbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q = 1) :
    (∀ p : G.Production R, Condensation.IsExit G R p →
      ∀ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S,
        (Skeleton.Derivation.node p ch).prob (G.diversityRows G.diversityExportVector m) =
          m R p * G.diversityChargedLfp G.diversityExportVector m R / G.n R) ∧
    ((∀ τ τ' : G.Derivation R, G.IsStayFree τ → G.IsStayFree τ' →
        τ.prob (G.diversityRows G.diversityExportVector m) =
          τ'.prob (G.diversityRows G.diversityExportVector m)) ↔
      ∀ p p' : G.Production R, Condensation.IsExit G R p → Condensation.IsExit G R p' →
        m R p = m R p') := by
  exact PricedGrammars.Skeleton.diversityRows_prob_of_isStayFree_shares G hG
      R hbelow m hm hmbelow

/-- **E-IV-13(b, single rule)** (IV.13 (b), single-rule case). Let no cyclic component lie
strictly below `C(R)`, and let `C(R) = {R}` with exactly one stay `s`, of in-component multiplicity
`k`. At the base all derivations from `R` with `st(τ) = j` are equiprobable, with
probability `[(Γ̄_D(R)/n_R) e^{−g(s)}]^j (Γ̄_D(R)/n_R)^{(k−1)j+1}`.

Reading: `g` is the stay gain at the base (`G.stayGain G.diversityExportVector G.equalShares`); the
in-component multiplicity is `Condensation.stayMult`. That `C(R)` is cyclic is not a further
hypothesis: a stay of `R` references a rule of `C(R) = {R}`, that is `R` itself. -/
theorem diversityBase_prob_of_single_stay {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G R) (hC : Condensation.component G R = {R})
    (s : G.Production R)
    (hs : ∀ q : G.Production R, Condensation.IsStay G R q ↔ q = s) (k : ℕ)
    (hk : Condensation.stayMult G R s = k) (j : ℕ) (τ : G.Derivation R)
    (hτ : G.stayCount τ = j) :
    τ.prob G.diversityBase.rows =
      ((G.diversityBase.solvedCharge R / G.n R) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares R s)) ^ j *
        (G.diversityBase.solvedCharge R / G.n R) ^ ((k - 1) * j + 1) := by
  exact PricedGrammars.Skeleton.diversityBase_prob_of_single_stay G hG R
      hbelow hC s hs k hk j τ hτ

/-- **E-IV-13(b, linear)** (IV.13 (b), linear case). Let no cyclic component lie strictly
below `C(R)`, and let `C(R)` be linear with exactly one stay at every rule. Along the forced path
`R_0 = R`, `R_{i+1}` the target in `C(R)` of the stay `s(R_i)`, every derivation from `R` with
`st(τ) = j` has probability `Π_{i<j} (Γ̄_D(R_i)/n_{R_i}) e^{−g(s(R_i))} · Γ̄_D(R_j)/n_{R_j}`
(so all such derivations are equiprobable).

Reading: the forced path and the stays are given as data (`Q`, `s`) with the hypotheses that
determine them; the stay of a rule of a linear component has a unique target in the component. -/
theorem diversityBase_prob_of_linear_one_stay {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hG : G.Productive) (R : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G R) (hlin : Condensation.IsLinearComponent G R)
    (hone : ∀ S ∈ Condensation.component G R, ∃! p : G.Production S, Condensation.IsStay G S p)
    (Q : ℕ → V) (s : ∀ S : V, G.Production S) (hQ0 : Q 0 = R)
    (hQC : ∀ i, Q i ∈ Condensation.component G R) (hs : ∀ i, Condensation.IsStay G (Q i) (s (Q i)))
    (htarget : ∀ i, G.mult (Q i) (s (Q i)) (Q (i + 1)) ≠ 0) (j : ℕ) (τ : G.Derivation R)
    (hτ : G.stayCount τ = j) :
    τ.prob G.diversityBase.rows =
      (∏ i ∈ Finset.range j, (G.diversityBase.solvedCharge (Q i) / G.n (Q i)) *
          Real.exp (-G.stayGain G.diversityExportVector G.equalShares (Q i) (s (Q i)))) *
        (G.diversityBase.solvedCharge (Q j) / G.n (Q j)) := by
  exact PricedGrammars.Skeleton.diversityBase_prob_of_linear_one_stay G hG R
      hbelow hlin hone Q s hQ0 hQC hs htarget j τ hτ

/-- WITNESS grammar of IV.13(c): `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` — rule `0` is `A`, rule `1` is
`B`; production `0` of each rule is the stay, production `1` the exit. -/
abbrev branchPair : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if p = 0 then (if R = 0 ∧ S = 1 then 2 else if R = 1 ∧ S = 0 then 1 else 0)
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13(c)** (IV.13 (c); WITNESS, branching with one stay per rule). On
`A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` (a branching component, one stay per rule), the derivations from
`A` with three stays take (at least) two distinct base probabilities.

Reading: "take two distinct probabilities" is stated as the existence of two derivations with
three stays and different probabilities, together with the witness's hypotheses (branching, one
stay per rule). -/
theorem witness_branchPair_stayCount_eq_three_prob_ne :
    Condensation.IsBranchingComponent branchPair 0 ∧
    (∀ S, ∃! p : branchPair.Production S, Condensation.IsStay branchPair S p) ∧
    ∃ τ τ' : branchPair.Derivation 0,
      branchPair.stayCount τ = 3 ∧ branchPair.stayCount τ' = 3 ∧
      τ.prob branchPair.diversityBase.rows ≠ τ'.prob branchPair.diversityBase.rows := by
  exact ⟨Skeleton.LevelFairnessWitness.branchPair_isBranchingComponent,
      Skeleton.LevelFairnessWitness.branchPair_existsUnique_isStay,
      Skeleton.LevelFairnessWitness.branchPair_exists_stayCount_eq_three_prob_ne⟩

/-- WITNESS grammar of IV.13(d): `R → c | ⟨B⟩`, `B → b⟨B⟩ | b′` — rule `0` is `R` (production `0`
is `c`, production `1` is `⟨B⟩`), rule `1` is `B` (production `0` is `b⟨B⟩`, production `1` is
`b′`). -/
abbrev selfLoopBelow : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if S = 1 ∧ ((R = 0 ∧ p = 1) ∨ (R = 1 ∧ p = 0)) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13(d)** (IV.13 (d); WITNESS that the below-hypothesis is necessary). On
`R → c | ⟨B⟩`, `B → b⟨B⟩ | b′` (`R` acyclic, a cyclic `B` below): `Γ̄_D(B) = √2`,
`eff_D(B) ≈ 2.35186`, `Γ̄_D(R) = 2/(1 + eff_D(B)) ≈ 0.59668`; the stay-free derivations `R → c` and
`R → ⟨B⟩, B → b′` have probabilities `≈ 0.29834` and `≈ 0.49615`.

Reading: decimals are intervals of half a unit in the last digit; the two derivations are named by
their multisets of applications. -/
theorem witness_selfLoopBelow_isStayFree_prob_abs_sub_lt :
    Condensation.IsAcyclicComponent selfLoopBelow 0 ∧ ¬ Condensation.IsAcyclicComponent
        selfLoopBelow 1 ∧
    Condensation.StrictlyBelow selfLoopBelow 1 0 ∧
    selfLoopBelow.diversityBase.solvedCharge 1 = Real.sqrt 2 ∧
    |selfLoopBelow.diversityExportVector 1 - 2.35186| < 0.000005 ∧
    selfLoopBelow.diversityBase.solvedCharge 0 = 2 / (1 + selfLoopBelow.diversityExportVector
        1) ∧
    |selfLoopBelow.diversityBase.solvedCharge 0 - 0.59668| < 0.000005 ∧
    ∃ τ₁ τ₂ : selfLoopBelow.Derivation 0,
      τ₁.uses = {⟨0, 0⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨1, 1⟩} ∧
      selfLoopBelow.IsStayFree τ₁ ∧ selfLoopBelow.IsStayFree τ₂ ∧
      |τ₁.prob selfLoopBelow.diversityBase.rows - 0.29834| < 0.000005 ∧
      |τ₂.prob selfLoopBelow.diversityBase.rows - 0.49615| < 0.000005 := by
  exact ⟨Skeleton.LevelFairnessWitness.selfLoopBelow_isAcyclicComponent_zero,
      Skeleton.LevelFairnessWitness.selfLoopBelow_not_isAcyclicComponent_one,
      Skeleton.LevelFairnessWitness.selfLoopBelow_strictlyBelow,
      Skeleton.LevelFairnessWitness.selfLoopBelow_one.1,
      Skeleton.LevelFairnessWitness.selfLoopBelow_abs_diversityExportVector_sub_lt,
      Skeleton.LevelFairnessWitness.selfLoopBelow_solvedCharge_zero,
      Skeleton.LevelFairnessWitness.selfLoopBelow_abs_solvedCharge_sub_lt,
      Skeleton.LevelFairnessWitness.selfLoopBelow_exists_isStayFree_prob_abs_sub_lt⟩

/-- WITNESS grammar of IV.13(e): `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t₁ | t₂` — rule `0` is `A`
(productions `0`, `1`, `2` in that order), rule `1` is `T`. -/
abbrev twoStay : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 3 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ ((p.val = 0 ∧ S = 0) ∨ p.val = 1) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13(e)** (IV.13 (e); WITNESS, two stays in a linear component). On `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`,
`T → t₁ | t₂` (single-rule linear, acyclic below, `γ_D = 1/2` on the second stay):
`Γ̄_D(A) = (1 + √5)/2`; the derivation with the one stay `⟨A⟩⟨T⟩` (and `T → t₁`) stands to the
derivation with the one stay `⟨A⟩` in the ratio `(1 + Γ̄_D(A))/(1 + 2Γ̄_D(A)) ≈ 0.61803`. So equal
probability at equal stay count (level fairness) can fail once a rule has two stays. For a
single-rule component with nothing cyclic below, `diversityBase_levelFair_iff` says exactly when it
holds; for larger components no exact condition is stated in this file.

Reading: the two derivations are `A → ⟨A⟩, A → a` and `A → ⟨A⟩⟨T⟩, A → a, T → t₁`, named by their
applications; the ratio is second over first. -/
theorem witness_twoStay_stayCount_eq_one_prob_div :
    Condensation.component twoStay 0 = {0} ∧ Condensation.IsLinearComponent twoStay
        0 ∧
    Condensation.IsAcyclicStrictlyBelow twoStay 0 ∧
    twoStay.diversityCharge 0 1 = 1 / 2 ∧
    twoStay.diversityBase.solvedCharge 0 = (1 + Real.sqrt 5) / 2 ∧
    ∃ τ₁ τ₂ : twoStay.Derivation 0,
      τ₁.uses = {⟨0, 0⟩, ⟨0, 2⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩} ∧
      twoStay.stayCount τ₁ = 1 ∧ twoStay.stayCount τ₂ = 1 ∧
      τ₂.prob twoStay.diversityBase.rows / τ₁.prob twoStay.diversityBase.rows =
        (1 + twoStay.diversityBase.solvedCharge 0) /
          (1 + 2 * twoStay.diversityBase.solvedCharge 0) ∧
      |τ₂.prob twoStay.diversityBase.rows /
          τ₁.prob twoStay.diversityBase.rows - 0.61803| < 0.000005 := by
  exact ⟨Skeleton.LevelFairnessWitness.twoStay_component 0,
      Skeleton.LevelFairnessWitness.twoStay_isLinearComponent,
      Skeleton.LevelFairnessWitness.twoStay_isAcyclicStrictlyBelow,
      Skeleton.LevelFairnessWitness.twoStay_diversityCharge_zero_one,
      Skeleton.LevelFairnessWitness.twoStay_solvedCharge,
      Skeleton.LevelFairnessWitness.twoStay_exists_stayCount_eq_one_prob_ratio⟩

/-- **E-IV-14(priced)** (IV.14 at every priced grammar). At every priced grammar and every component
`C = C(R)`: `occ_C = (I − M_C)^{-1}𝟙` is finite (its Neumann series converges on `C` and it solves
`occ = 𝟙 + M_C occ` there); at a component of one rule, cyclic or not, it is `1/(1 − ρ_C)`, which is
`1` at an acyclic one; in a linear component the in-component rows of `M_C` sum to at most one.

Reading: "finite" is summability of the Neumann series of the block at every rule of `C`, with the
linear equation on `C`; `ρ_C` is `Matrix.componentRadius` of the mean matrix on `C`.

Kept, though the proof does not read it: that `S` lies in the component. The occupancy is a vector
on the component, and the equation is the one it solves there. -/
theorem summable_componentOccupancy_meanMat {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.PricedGrammar) (R : V) :
    (∀ S ∈ Condensation.component G R, Summable fun k : ℕ =>
      ((P.meanMat.blockOn (↑(Condensation.component G R) : Set V) ^ k) *ᵥ (1 : V → ℝ)) S) ∧
    (∀ S ∈ Condensation.component G R,
      componentOccupancy P.meanMat (Condensation.component G R) S =
        1 + ∑ T ∈ Condensation.component G R,
          P.meanMat S T * componentOccupancy P.meanMat (Condensation.component G R) T) ∧
    (Condensation.component G R = {R} →
      componentOccupancy P.meanMat (Condensation.component G R) R =
        1 / (1 - Matrix.componentRadius P.meanMat (Condensation.component G R))) ∧
    (Condensation.IsLinearComponent G R →
      ∀ S ∈ Condensation.component G R, ∑ T ∈ Condensation.component G R, P.meanMat S T ≤ 1) := by
  exact ⟨fun S _ => Skeleton.PricedGrammar.summable_componentOccupancy P
      (Condensation.component G R) S, fun S hS =>
      Skeleton.PricedGrammar.componentOccupancy_eq_one_add_sum P
      (Condensation.component G R) S hS, fun hR =>
      Skeleton.PricedGrammar.componentOccupancy_eq_one_div P
      (Condensation.component G R) R hR, fun hlin =>
      Skeleton.PricedGrammar.sum_component_meanMat_le_one_of_isLinearComponent P hlin⟩

/-- **E-IV-14(cut)** (IV.14 at every cut law of a cut pricing). The statement of
`summable_componentOccupancy_meanMat` for the mean matrix on `G` of the cut law of every cut pricing
(II.D13).

Reading: as `summable_componentOccupancy_meanMat`, with `M = cp.drawnMean`.

Kept, though the proof does not read it: that `S` lies in the component. The occupancy is a vector
on the component, and the equation is the one it solves there. -/
theorem summable_componentOccupancy_drawnMean {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (cp : G.CutPricing) (R : V) :
    (∀ S ∈ Condensation.component G R, Summable fun k : ℕ =>
      ((cp.drawnMean.blockOn (↑(Condensation.component G R) : Set V) ^ k) *ᵥ (1 : V → ℝ)) S) ∧
    (∀ S ∈ Condensation.component G R,
      componentOccupancy cp.drawnMean (Condensation.component G R) S =
        1 + ∑ T ∈ Condensation.component G R,
          cp.drawnMean S T * componentOccupancy cp.drawnMean (Condensation.component G R) T) ∧
    (Condensation.component G R = {R} →
      componentOccupancy cp.drawnMean (Condensation.component G R) R =
        1 / (1 - Matrix.componentRadius cp.drawnMean (Condensation.component G R))) ∧
    (Condensation.IsLinearComponent G R →
      ∀ S ∈ Condensation.component G R, ∑ T ∈ Condensation.component G R, cp.drawnMean S T ≤ 1)
          := by
  exact ⟨fun S _ => Skeleton.CutPricing.summable_componentOccupancy cp
      (Condensation.component G R) S, fun S hS =>
      Skeleton.CutPricing.componentOccupancy_eq_one_add_sum cp
      (Condensation.component G R) S hS, fun hR =>
      Skeleton.CutPricing.componentOccupancy_eq_one_div cp
      (Condensation.component G R) R hR, fun hlin =>
      Skeleton.CutPricing.sum_component_drawnMean_le_one_of_isLinearComponent cp hlin⟩

/-! ### IV.15 — what the charge responds to; gauges -/

/-- **E-IV-15(a)** (IV.15 (a)). *Monotonicity.* If `pool ≤ pool′` at every rule strictly below
`C = C(R)`, then `γ_{pool′} ≤ γ_pool` on `C` and `Γ̄_{pool′,m} ≤ Γ̄_{pool,m}` on `C`, at every share
vector; and within a rule, of two productions with equal `inSum`, the one with larger `below` has
strictly smaller production charge and, at equal shares of the two, strictly larger probability.
Reading: "on the rules strictly below `C`" is `Condensation.StrictlyBelow G S R`; the conclusions
are read on the rules of `C(R)`. -/
theorem diversityPricing_mono_below {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool pool' : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hpool' : ∀ S, 0 < pool' S) (m : G.ProdFun) (hm : G.IsShareVector m) (R : V)
    (hle : ∀ S, Condensation.StrictlyBelow G S R → pool S ≤ pool' S) :
    (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      Condensation.charge G pool' S q ≤ Condensation.charge G pool S q) ∧
    (∀ S ∈ Condensation.component G R,
        G.diversityChargedLfp pool' m S ≤ G.diversityChargedLfp pool m S) ∧
    ∀ p p' : G.Production R,
      Condensation.inSum G (G.diversityChargedLfp pool m) R p =
          Condensation.inSum G (G.diversityChargedLfp pool m) R p' →
      Condensation.below G pool R p < Condensation.below G pool R p' →
      G.diversityProdCharge pool m R p' < G.diversityProdCharge pool m R p ∧
        (m R p = m R p' → G.diversityRows pool m R p < G.diversityRows pool m R p') := by
  exact G.diversityPricing_mono_below hG hpool hpool' hm.1 R hle

/-- **E-IV-15(b)** (IV.15 (b)). *Component gauge.* Multiplying the charge on one component `C` by
`λ > 0` multiplies `Γ̄|_C` by `λ`, leaves `Γ̄` off `C` alone, and changes no row, no mean matrix and
no export: the Diversity pricing is defined up to one positive scale per component, so a global
least charge and comparisons of solved charges across components are not invariants of the pricing.
Reading: stated for the cut skeleton at an arbitrary positive charge `γ` on `G_cut` and an
arbitrary share vector (the Diversity charge at an export vector is one such `γ`); `γ'` is given by
the equation of the hypothesis.
Reading: "no export" is that the diversity of the cut law is unchanged at every rule, so every
charge read from it is unchanged. -/
theorem cutGraph_componentGauge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ : G.ProdFun)
    (hγ : (Condensation.cutGraph G).IsPositiveCharge γ) (m : G.ProdFun) (hm : G.IsShareVector m)
    (R : V) (lam : ℝ) (hlam : 0 < lam) (γ' : G.ProdFun)
    (hγ' : ∀ S (q : G.Production S), γ' S q =
      if S ∈ Condensation.component G R then lam * γ S q else γ S q) :
    (∀ S ∈ Condensation.component G R, (Condensation.cutGraph G).chargedLfp γ' m S =
      lam * (Condensation.cutGraph G).chargedLfp γ m S) ∧
    (∀ S ∉ Condensation.component G R, (Condensation.cutGraph G).chargedLfp γ' m S =
      (Condensation.cutGraph G).chargedLfp γ m S) ∧
    (Condensation.cutGraph G).chart γ' m = (Condensation.cutGraph G).chart γ m ∧
    G.meanMatrix ((Condensation.cutGraph G).chart γ' m) =
      G.meanMatrix ((Condensation.cutGraph G).chart γ m) ∧
    ∀ S, G.derivationDiversity ((Condensation.cutGraph G).chart γ' m) S =
      G.derivationDiversity ((Condensation.cutGraph G).chart γ m) S := by
  exact G.cutGraph_componentGauge hG hγ hm.1 R hlam γ' hγ'

/-- **E-IV-15(c)** (IV.15 (c)). *Exports are not a gauge.* Multiplying every export by `c > 0`
multiplies a production's charge by `c^{−ext(p)}`, `ext(p) := Σ_{S∉C(R)} c_p(S)`; for `c ≠ 1` this
is a common factor on the productions of `R` iff `ext` is constant on `out(R)`.

Reading: `ext` is the sum of the multiplicities outside `C(R)`, read as an integer exponent
(`zpow`); "a common factor on the productions of `R`" is the existence of one `λ` scaling every
production's charge at `R`.

Widened: productivity is not read. -/
theorem charge_smul_pool_zpow_iff_sum_compl_const {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (c : ℝ) (hc : 0 < c) (R : V) :
    (∀ p : G.Production R, Condensation.charge G (fun S => c * pool S) R p =
      c ^ (-∑ S ∈ (Condensation.component G R)ᶜ, (G.mult R p S : ℤ)) *
        Condensation.charge G pool R p) ∧
    (c ≠ 1 →
      ((∃ lam : ℝ, ∀ p : G.Production R, Condensation.charge G (fun S => c * pool S) R p =
          lam * Condensation.charge G pool R p) ↔
        ∀ p p' : G.Production R, (∑ S ∈ (Condensation.component G R)ᶜ, G.mult R p S) =
          ∑ S ∈ (Condensation.component G R)ᶜ, G.mult R p' S)) := by
  exact ⟨fun p => Condensation.charge_smul_pool_zpow G pool c R p,
    fun hc1 => Condensation.charge_smul_pool_iff_sum_compl_const G pool hpool hc hc1 R⟩

/-- WITNESS grammar of IV.15(c): `R → ⟨S⟩ | t`, `S → s` — rule `0` is `R` (production `0` is
`⟨S⟩`, production `1` is the terminal `t`), rule `1` is `S` with one terminal production. -/
abbrev exitStopGrammar : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-15(c, witness)** (IV.15 (c), witness). On `R → ⟨S⟩ | t` the outside multiplicity `ext` is
not constant on `out(R)` (it is `1` at `⟨S⟩` and `0` at `t`), so a common factor `c ≠ 1` on the
exports is not a gauge of the row of `R`.
Reading: the two productions of `R` are `0 = ⟨S⟩` and `1 = t`; the theorem states that `ext` is not
constant, and the rest follows by the equivalence in E-IV-15(c). -/
theorem witness_exitStopGrammar_not_sum_compl_const :
    ¬ ∀ p p' : exitStopGrammar.Production 0,
      (∑ S ∈ (Condensation.component exitStopGrammar 0)ᶜ, exitStopGrammar.mult 0 p S) =
        ∑ S ∈ (Condensation.component exitStopGrammar 0)ᶜ, exitStopGrammar.mult 0 p' S := by
  exact ExitStopGrammar.not_sum_compl_const

/-- **E-IV-15(d)** (IV.15 (d)). *Outside-uniform components.* On an outside-uniform component `C`
the Diversity pricing at any export vector equals the unit-charge (`γ ≡ 1`) pricing of `G` with the
rules below priced in, on `C`, whatever lies below; there the solved charges of the two pricings
differ by one scale.

Reading: the export vector is `pool`, with `0 < pool S` at every rule `S`; a Diversity export vector
at `m` (E-IV-2(a)) is one, by the first part of `G.IsDiversityExportVector m pool`;
"the pricing of `G` below priced in" is `G.chart G.unitCharge m`, the chart of `G` itself, not of
`G_cut`; "equals on `C`" is equality of the rows at the rules of `C`, the second conjunct; the first
is the scale: one `lam > 0` with `Γ̄(S) = lam · Γ̄_{pool,m}(S)` at every rule `S` of `C`. -/
theorem diversityRows_eq_chart_unitCharge_of_outsideUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m)
    (pool : V → ℝ) (hpool : ∀ S, 0 < pool S) (R : V)
    (hou : Condensation.IsOutsideUniform G (Condensation.component G R)) :
    (∃ lam : ℝ, 0 < lam ∧ ∀ S ∈ Condensation.component G R,
      G.chargedLfp G.unitCharge m S = lam * G.diversityChargedLfp pool m S) ∧
    ∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows pool m S q = G.chart G.unitCharge m S q := by
  exact ⟨G.exists_chargedLfp_unitCharge_eq_mul_of_outsideUniform hG hm.1 hpool R hou,
    G.diversityRows_eq_chart_unitCharge_of_outsideUniform hG hm.1 hpool R hou⟩

/-! ### IV.16 — why the family prices variety through the charge (witnesses) -/

/-- **E-IV-16(a)** (IV.16 (a); WITNESS "size, not variety"). For every `L ≥ 1` there are a skeleton
and acyclic-below rules `S₁, S₂` with unit-charge solved charges `Γ̄(S₁) = Γ̄(S₂) = L`,
`|Der(S₁)| = 1` and `|Der(S₂)| = 2^{L−1}`: the unit charge splits `R → ⟨S₁⟩ | ⟨S₂⟩` evenly, the
Diversity charge in the ratio `1 : 2^{L−1}`.

Reading: the unit charge is `G.unitCharge` (a skeleton's `cost` field is never read here); the
solved charges are the priced-in solve of `G`, which at `γ ≡ 1` is the expected size. Each of the
two productions `p₁`, `p₂` references exactly one rule, once (`S₁`, resp. `S₂`), so the split is
exactly `R → ⟨S₁⟩ | ⟨S₂⟩`.
Reading: the family of witnesses is stated as an existence over a carrier `Fin n`. -/
theorem sizeNotVariety_exactExits (L : ℕ) (hL : 1 ≤ L) :
    ∃ (n : ℕ) (G : Skeleton (Fin n)) (R S₁ S₂ : Fin n) (p₁ p₂ : G.Production R),
      G.Productive ∧ p₁ ≠ p₂ ∧ (∀ q : G.Production R, q = p₁ ∨ q = p₂) ∧
      Condensation.IsExit G R p₁ ∧ Condensation.IsExit G R p₂ ∧
      Condensation.IsAcyclicBelow G S₁ ∧ Condensation.IsAcyclicBelow G S₂ ∧
      (∀ S, G.mult R p₁ S = if S = S₁ then 1 else 0) ∧
      (∀ S, G.mult R p₂ S = if S = S₂ then 1 else 0) ∧
      G.chargedLfp G.unitCharge G.equalShares S₁ = (L : ℝ) ∧
      G.chargedLfp G.unitCharge G.equalShares S₂ = (L : ℝ) ∧
      Nat.card (G.Derivation S₁) = 1 ∧ Nat.card (G.Derivation S₂) = 2 ^ (L - 1) ∧
      G.chart G.unitCharge G.equalShares R p₁ = G.chart G.unitCharge G.equalShares R p₂ ∧
      G.diversityBase.rows R p₂ / G.diversityBase.rows R p₁ = (2 : ℝ) ^ (L - 1) := by
  exact VarietyThroughCharge.sizeNotVariety_exactExits L hL

/-- **E-IV-16(b)** (IV.16 (b), the general half). *Unnormalised shares instead of a charge.* Pricing
at the unit charge with the unnormalised shares `m_p = below(p)` (not a share vector) is safe —
proper, strictly positive and subcritical — when `Σ_p below(p) ≤ n_R` at every rule.
Reading: a "safe" pricing is one that is proper, strictly positive and subcritical; the unnormalised
shares are a production function, not a share vector. -/
theorem chart_unitCharge_below_safe {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hdom : ∀ R, ∑ p : G.Production R, Condensation.below G pool R p ≤ (G.n R : ℝ)) :
    G.IsProperLaw (G.chart G.unitCharge (Condensation.below G pool)) ∧
    G.IsPositiveLaw (G.chart G.unitCharge (Condensation.below G pool)) ∧
    G.IsSubcriticalLaw (G.chart G.unitCharge (Condensation.below G pool)) := by
  exact VarietyThroughCharge.chart_unitCharge_below_safe G hG pool hpool hdom

/-- **E-IV-16(b, witness)** (IV.16 (b), witness). On `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t₁ | … | t₄`, the
pricing at these unnormalised shares at the unit charge is supercritical on the cut skeleton,
`ρ = (9 − √17)/4 > 1`; on `G` itself `ρ = 1` exactly, critical; the Diversity charge gives
`ρ = (21 − √185)/16 < 1`.
Reading: the unnormalised shares are `below` at the frozen export vector `eff_D`; the radius on
`G_cut` is that of the mean matrix of the cut skeleton's own pricing rows, the radius on `G` that of
the pricing of `G` itself, with the references below priced in, and the Diversity radius that of the
mean matrix of the base law on `G`. -/
theorem witness_tripleGrammar_one_lt_realRadius_cutGraph :
    Matrix.realRadius ((Condensation.cutGraph tripleGrammar).meanMatrix
        ((Condensation.cutGraph tripleGrammar).chart tripleGrammar.unitCharge
          (Condensation.below tripleGrammar tripleGrammar.diversityExportVector))) =
      (9 - Real.sqrt 17) / 4 ∧
    1 < (9 - Real.sqrt 17) / 4 ∧
    Matrix.realRadius (tripleGrammar.meanMatrix
        (tripleGrammar.chart tripleGrammar.unitCharge
          (Condensation.below tripleGrammar tripleGrammar.diversityExportVector))) = 1 ∧
    Matrix.realRadius (tripleGrammar.diversityMean tripleGrammar.diversityExportVector
        tripleGrammar.equalShares) = (21 - Real.sqrt 185) / 16 := by
  exact VarietyThroughCharge.tripleGrammar_unnormalizedShareRadii

/-- **E-IV-16(c)** (IV.16 (c)). *Normalised shares instead.* The shares
`m_p = n_R below(p)/Σ_q below(q)` are a share vector, but at the unit charge two productions of a
rule, two exits among them, stand in the ratio `(below(p)/below(p′))·(Γ̄(p′)/Γ̄(p))`: exit balancing
is lost unless the solved charges through the exits at the unit charge coincide.

Reading: `Γ̄(·)` is the solved charge through the productions of the unit-charge pricing of `G` at
those shares, `G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m)`. -/
theorem normalizedBelow_exitRatio {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (m : G.ProdFun) (hmdef : ∀ R (p : G.Production R), m R p =
      (G.n R : ℝ) * Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool
          R q) :
    G.IsShareVector m ∧
    ∀ R (p p' : G.Production R),
      G.chart G.unitCharge m R p / G.chart G.unitCharge m R p' =
        (Condensation.below G pool R p / Condensation.below G pool R p') *
          (G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p' /
            G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p) ∧
      (G.chart G.unitCharge m R p / G.chart G.unitCharge m R p' =
          Condensation.below G pool R p / Condensation.below G pool R p' ↔
        G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p =
          G.prodChargeFun G.unitCharge (G.chargedLfp G.unitCharge m) R p') := by
  exact VarietyThroughCharge.normalizedBelow_exitRatio G hG pool hpool m hmdef

/-! ### IV.17 — the Diversity base grammar -/

/-- **E-IV-17(a)** (IV.17 (a)). `B_D` exists, is unique and is a function of the
multiplicities `c_p(S)` and counts `n_R` alone: relabelling the productions of each rule (by any
bijection preserving multiplicities, whatever the `cost` fields) changes no export, charge, solved
charge, production charge or probability.

Reading: "exists and is unique" is the unique Diversity export vector at `𝟙`. A skeleton carries no
tokens, so changing them changes nothing here.
Reading: IV.17(a) says further that factoring a stay across a fresh rule keeps the exit ratios of
the rule (`factoring_graph_diversityBase_rows_div_of_isExit`) and can move its export
(`witness_staySplitGrammar_moveAll_diversityExportVector`). -/
theorem diversityBase_relabel {V : Type*} [Fintype V] [DecidableEq V] (G G' : Skeleton V)
    (hG : G.Productive) (e : ∀ R, G.Production R ≃ G'.Production R)
    (he : ∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p S) :
    (∃! pool : V → ℝ, G.IsDiversityExportVector G.equalShares pool) ∧
    G'.diversityExportVector = G.diversityExportVector ∧
    (∀ R (p : G.Production R), G'.diversityCharge R (e R p) = G.diversityCharge R p) ∧
    G'.diversityBase.solvedCharge = G.diversityBase.solvedCharge ∧
    (∀ R (p : G.Production R),
        G'.diversityBase.prodSolvedCharge R (e R p) = G.diversityBase.prodSolvedCharge R p) ∧
    ∀ R (p : G.Production R), G'.diversityBase.rows R (e R p) = G.diversityBase.rows R p := by
  exact Skeleton.diversityBase_relabel G G' hG e he

/-- **E-IV-17(a, factoring)** (IV.17 (a)). Factoring a stay across a fresh rule keeps the
exit ratios of the rule: for a factoring `f` of a stay of `R = f.rule` (part of its references
moved to a fresh single-production rule, which the stay then references once), any two exits
`e, e′` of `R` stand in the same ratio at the Diversity base of the factored skeleton as at the
base of `G`.

Reading: "factoring a stay across a fresh rule" is `Skeleton.Factoring` with `f.IsOnStay` (any
kept and moved parts of the stay's references, component references included); the factored skeleton
`f.graph` is on `Option V`, `none` the fresh rule, the old productions read by `f.oldProduction`.
Productivity and `n_R ≥ 1` of `f.graph` follow from those of `G`, so no hypothesis is added. The
ratio is stated at `R` only. -/
theorem factoring_graph_diversityBase_rows_div_of_isExit {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (hG : G.Productive) (f : G.Factoring) (hstay : f.IsOnStay)
    (e e' : G.Production f.rule) (he : Condensation.IsExit G f.rule e)
    (he' : Condensation.IsExit G f.rule e') :
    f.graph.diversityBase.rows (some f.rule) (f.oldProduction e) /
        f.graph.diversityBase.rows (some f.rule) (f.oldProduction e') =
      G.diversityBase.rows f.rule e / G.diversityBase.rows f.rule e' := by
  exact f.graph_diversityBase_rows_div_of_isExit hG hstay he he'

/-- WITNESS grammar of IV.17(a), before the factoring: `L → a b ⟨L⟩ | c` — production `0` the stay,
production `1` the exit; the grammar of IV.12 again. -/
abbrev staySplitGrammar : Skeleton (Fin 1) := stayExitGraph

/-- **E-IV-17(a, witness)** (IV.17 (a); WITNESS that a factoring can move the export).
`L → a b ⟨L⟩ | c` has `eff(L) = 2.3518…`; factoring its stay across a fresh rule,
`L → a⟨M⟩ | c`, `M → b⟨L⟩`, gives `eff(L) = 1.9612…`.

Reading: `eff(L)` is the Diversity export vector at `L`; `2.3518…` is the interval `[2.3518,
2.3519)`. Reading: the factored skeleton is that of `Factoring.moveAll 0 0` of the stay (every
reference moved; tokens are not part of a skeleton), with `L = some 0` and `M = none`. -/
theorem witness_staySplitGrammar_moveAll_diversityExportVector :
    2.3518 ≤ staySplitGrammar.diversityExportVector 0 ∧
    staySplitGrammar.diversityExportVector 0 < 2.3519 ∧
    Condensation.IsStay staySplitGrammar 0 0 ∧
    1.9612 ≤
      (Skeleton.Factoring.moveAll (G := staySplitGrammar) 0 0).graph.diversityExportVector
        (some 0) ∧
    (Skeleton.Factoring.moveAll (G := staySplitGrammar) 0 0).graph.diversityExportVector
      (some 0) < 1.9613 := by
  exact ⟨StaySplitWitness.diversityExportVector_zero_bounds.1,
      StaySplitWitness.diversityExportVector_zero_bounds.2, StaySplitWitness.isStay_zero_zero,
      StaySplitWitness.diversityExportVector_some_bounds.1,
          StaySplitWitness.diversityExportVector_some_bounds.2⟩

/-- **E-IV-17(b), (c)** (IV.17 (b), (c)). (b) `B_D` is admissible and safely priced: `γ_D ∈ (0,1]`
with a positive least charge, so `G` at `γ_D` is an admissible grammar at every start at which it is
preconditioned; `P_D` is proper, strictly positive and subcritical on `G` with IV.1's certificate
(`Γ̄_D = d + M_C Γ̄_D` on every component, the radius bound, `(Γ̄_D, Γ̄_D(·), 𝟙)` share-accounted on
`G_cut`); `Γ̄_D(R)` is the solved charge of the cut pricing, which is the expected `γ_D`-charge over
the piece of a derivation from `R` under the cut law.
(c) *Canonicity.* `P_D` is the unique proper subcritical assignment `Q` on `G` whose contributions
`Q(p|R)·(γ_D(p) + Σ_{S∈C(R)} c_p(S) Γ̄^cut_Q(S))` are equal within every rule, `Γ̄^cut_Q` the
expected charge `γ_D` on `G_cut` under `Q`.

Reading: "admissible" is `G.IsAdmissibleGrammar s γ_D` — preconditioned, productive, charge positive
on every active production, and nothing else. Preconditioning is a hypothesis of that predicate, not
a premise the mathematics reads.
Reading: two facts of Chapter II apply to `B_D` and are not restated. Its row identities hold at the
cut law (standing clause (i) of II.D13); and to read a solved charge as an expected charge over
whole derivations of `G`, the cut law is first charted on `G` itself (II.27(b)).
Reading: `Γ̄^cut_Q` is `(Condensation.cutGraph G).expectedCharge γ_D Q`, and the bracket is
`(Condensation.cutGraph G).prodChargeAtExpected γ_D Q`; the expectation over the piece is the
Bochner integral of the piece's accumulated charge under the derivation measure of `P_D` (stated for
every
properness proof, properness itself being asserted).
Reading: "assignment" in (c) is a production function whose rows are proper, as in I.16(a);
subcriticality is read on `G` (I.22 makes it the same on `G_cut`).
Reading: IV.17(d) puts together E-IV-10, E-IV-7(a) and E-IV-13 at the base and has no theorem of its
own. -/
theorem diversityBase_safePricing {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) :
    -- (b)
    (∀ R (p : G.Production R), 0 < G.diversityCharge R p ∧ G.diversityCharge R p ≤ 1) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), c ≤ G.diversityCharge R p) ∧
    (∀ s : V, G.IsPreconditioned s → G.IsAdmissibleGrammar s G.diversityCharge) ∧
    G.IsProperLaw G.diversityBase.rows ∧ G.IsPositiveLaw G.diversityBase.rows ∧
    G.IsSubcriticalLaw G.diversityBase.rows ∧
    (∀ R, G.diversityBase.solvedCharge R =
      G.diversityChargePerNode G.diversityExportVector G.equalShares R +
        ∑ S ∈ Condensation.component G R,
          G.diversityMean G.diversityExportVector G.equalShares R S * G.diversityBase.solvedCharge
              S) ∧
    (∀ R, Matrix.componentRadius (G.diversityMean G.diversityExportVector G.equalShares)
        (Condensation.component G
        R) ≤
        1 - (Condensation.component G R).inf' ⟨R, Condensation.mem_component_self G R⟩
              (G.diversityChargePerNode G.diversityExportVector G.equalShares) /
            (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩
              G.diversityBase.solvedCharge) ∧
    (Condensation.cutGraph G).IsShareAccounted
        G.diversityBase.solvedCharge G.diversityBase.prodSolvedCharge
      G.equalShares ∧
    (∀ hP : G.IsProperLaw G.diversityBase.rows, ∀ R,
      G.diversityBase.solvedCharge R =
        ∫ τ, Skeleton.Derivation.pathStat (G := Condensation.cutGraph G)
          G.diversityCharge (G.piece τ) ∂G.derivationMeasure G.diversityBase.rows hP R) ∧
    -- (c)
    (∀ R (p p' : G.Production R),
      G.diversityBase.rows R p *
          (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge
              G.diversityBase.rows R p =
        G.diversityBase.rows R p' *
          (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge
              G.diversityBase.rows R p') ∧
    ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsSubcriticalLaw Q →
      (∀ R (p p' : G.Production R),
        Q R p * (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge Q R p =
          Q R p' * (Condensation.cutGraph G).prodChargeAtExpected G.diversityCharge Q R p') →
      Q = G.diversityBase.rows := by
  exact Skeleton.diversityBase_safePricing G hG

/-- **E-IV-17(e)** (IV.17 (e)). *Pruning neutral.* For a start `s`, the base of the
preconditioned skeleton is the restriction of `B_D` to `Reach(s)`: exports, charges, solved
charges and prices agree there.

Reading: the preconditioned skeleton is `G.precondition s` (its productions are those of `G`). -/
theorem diversityBase_precondition {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (R : {R : V // R ∈ G.reachSet s}) :
    (G.precondition s).diversityExportVector R = G.diversityExportVector R.1 ∧
    (∀ p : (G.precondition s).Production R,
      (G.precondition s).diversityCharge R p = G.diversityCharge R.1 p) ∧
    (G.precondition s).diversityBase.solvedCharge R = G.diversityBase.solvedCharge R.1 ∧
    ∀ p : (G.precondition s).Production R,
      (G.precondition s).diversityBase.rows R p = G.diversityBase.rows R.1 p := by
  exact Skeleton.diversityBase_precondition G hG s R

/-! ### IV.18 — what a sub-space shows above; derivation probabilities in pricing coordinates -/

/-- **E-IV-18(a)** (IV.18 (a), for structure changes inside a sub-space). *Sufficient statistic.*
Replace the sub-skeleton `D` reachable only through a rule `R_sub` by any productive sub-skeleton
with the same `eff_D(R_sub)`: charges, solved charges, rows and exports of the base agree at
every rule outside `D`. Everything a rule above observes of a sub-space is one positive real. The
same holds for the rows at the frozen charge for any two production functions `m`, `m'` agreeing
outside `D`.
Reading: "the sub-skeleton reachable only through `R_sub`" is a set `D ∋ R_sub` closed under
references (`hclosed`) which rules outside `D` enter only at `R_sub` (`hentry`); "replace it" is a
second skeleton `G'` on the same carrier agreeing with `G` at every rule outside `D`, through an
equivalence of production sets there. A replacement with more rules or fewer is covered too: give
both skeletons the same set of rules by adding to `D` unused rules with one terminal production.
Reading: that the new sub-skeleton is productive is carried by `hG'`; the equality of exports at
`R_sub` is the one real the rules above observe.

Widened: the share-vector conditions on `m` and `m'` are not read. -/
theorem diversity_subskeleton_abstraction {V : Type*} [Fintype V] [DecidableEq V] (G G' : Skeleton
    V)
    (hG : G.Productive) (hG' : G'.Productive)
    (D : Finset V) (Rsub : V) (hRsub : Rsub ∈ D)
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hclosed' : ∀ T ∈ D, ∀ (p : G'.Production T) (S : V), G'.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = Rsub)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    (hexp : G'.diversityExportVector Rsub = G.diversityExportVector Rsub)
    (m : G.ProdFun) (m' : G'.ProdFun)
    (hmagree : ∀ T (h : T ∉ D) (p : G.Production T), m' T (e T h p) = m T p) :
    ∀ T (h : T ∉ D),
      G'.diversityExportVector T = G.diversityExportVector T ∧
      G'.diversityBase.solvedCharge T = G.diversityBase.solvedCharge T ∧
      (∀ p : G.Production T, G'.diversityCharge T (e T h p) = G.diversityCharge T p) ∧
      (∀ p : G.Production T, G'.diversityBase.rows T (e T h p) = G.diversityBase.rows T p) ∧
      (∀ p : G.Production T, G'.diversityRows G'.diversityExportVector m' T (e T h p) =
        G.diversityRows G.diversityExportVector m T p) := by
  exact Skeleton.diversity_subskeleton_abstraction G G' hG hG' D
    Rsub hRsub hclosed hclosed' hentry e he hexp m m' hmagree

open Classical in
/-- **E-IV-18(b)** (IV.18 (b)). *Closed form.* For a derivation `τ` from `s`, `P_D(τ) = Π_{v cyclic}
(Γ̄_D(R_v) γ_D(p_v)/(n_{R_v} Γ̄_D(p_v))) · Π_{R_c} eff_D(R_c)^{k(R_c,τ)} / eff_D(s)^{[s acyclic]}`,
the first product over the nodes of `τ` at rules of cyclic components, `k(R_c,τ)` the number of
references to the cyclic rule `R_c` from productions of other components.

Reading: "the product over nodes at rules of cyclic components" is the product over productions
`(T, p)` with `C(T)` cyclic, of the node factor raised to the number of times `τ` uses `(T, p)`;
`k(R_c,τ)` is the sum, over productions `(U, q)` of rules `U` with `R_c ∉ C(U)`, of
`c_q(R_c)` times that use count.
Reading: `[s acyclic]` is `1` when `C(s)` is acyclic and `0` otherwise, so the divisor is
`eff_D(s)` or `1`. -/
theorem diversityBase_prob_eq_prod_pow {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (τ : G.Derivation s) :
    τ.prob G.diversityBase.rows =
      (∏ T : V, ∏ p : G.Production T,
          (if Condensation.IsAcyclicComponent G T then (1 : ℝ)
            else G.diversityBase.solvedCharge T * G.diversityCharge T p /
              ((G.n T : ℝ) * G.diversityBase.prodSolvedCharge T p)) ^ τ.useCount ⟨T, p⟩) *
        (∏ T : V, (if Condensation.IsAcyclicComponent G T then (1 : ℝ) else G.diversityExportVector
            T) ^
          ∑ U : V, ∑ q : G.Production U,
            (if T ∈ Condensation.component G U then 0 else G.mult U q T) * τ.useCount ⟨U, q⟩) /
        (if Condensation.IsAcyclicComponent G s then G.diversityExportVector s else 1) := by
  exact Skeleton.diversityBase_prob_eq_prod_pow G hG s τ

/-! ### IV.19 — handing the base on: the frozen-charge contract -/

/-- **E-IV-19(a)** (IV.19 (a)). For every
share vector `m`, the cut pricing at `(γ_D, m)` has a positive charge on `G_cut` and is proper,
strictly positive and subcritical on `G`; its exit ratios are those of `eff_D` times exit-share
ratios; `Γ̄_D` is a certified start: an upper bound of `Γ̄_{γ_D,m}` when one evaluation shows it a
supersolution, a lower bound when it shows it a subsolution.

Reading: "certified start" is the word I.11(c) fixes, a state that one evaluation of the operator
shows to be a super- or subsolution; the bound it then gives is stated as the two implications of
I.11(a),(b).
Reading: that a component's part of the pricing depends on the shares of its own rules alone is
`diversityFrozen_local`. -/
theorem diversityFrozen_contract {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (Condensation.cutGraph G).IsPositiveCharge G.diversityCharge ∧
    G.IsProperLaw (G.diversityRows G.diversityExportVector m) ∧
    G.IsPositiveLaw (G.diversityRows G.diversityExportVector m) ∧
    G.IsSubcriticalLaw (G.diversityRows G.diversityExportVector m) ∧
    (∀ R (p p' : G.Production R), Condensation.IsExit G R p → Condensation.IsExit G R p' →
      G.diversityRows G.diversityExportVector m R p / G.diversityRows G.diversityExportVector m R p'
          =
        (m R p / m R p') *
          ((∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p S) /
            ∏ S, G.derivationDiversity G.diversityBase.rows S ^ G.mult R p' S)) ∧
    ((Condensation.cutGraph G).IsSupersolution G.diversityCharge m G.diversityBase.solvedCharge →
      ∀ R, G.diversityChargedLfp G.diversityExportVector m R ≤ G.diversityBase.solvedCharge R)
          ∧
    ((Condensation.cutGraph G).IsSubsolution G.diversityCharge m G.diversityBase.solvedCharge →
      ∀ R, G.diversityBase.solvedCharge R ≤ G.diversityChargedLfp G.diversityExportVector m R)
          := by
  exact G.diversityFrozen_contract hG m hm

/-- **E-IV-19(a, local)** (IV.19 (a), locality). At the frozen charge, `Γ̄|_C`, `P|_C`,
`ρ(M_C)` and `occ_C` are functions of `m|_C` alone, so a component's radius reads no share below
it.

Reading: stated as agreement for any two production functions `m`, `m'` agreeing on the
productions of the rules of `C = C(R)`.

Widened: productivity and the share-vector conditions on
`m` and `m'` are not read.

Kept, though the proof does not read it: that `S` lies in `C`, in the clause on `occ_C`. The
occupancy of a component is read at its rules, as `Γ̄` and `P` are here. -/
theorem diversityFrozen_local {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (m m' : G.ProdFun) (R : V)
    (hmC : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, m S q = m' S q) :
    (∀ S ∈ Condensation.component G R,
      G.diversityChargedLfp G.diversityExportVector m S
          = G.diversityChargedLfp G.diversityExportVector m' S) ∧
    (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows G.diversityExportVector m S q = G.diversityRows G.diversityExportVector m' S
          q) ∧
    Matrix.componentRadius (G.diversityMean G.diversityExportVector m) (Condensation.component G R)
        =
      Matrix.componentRadius (G.diversityMean G.diversityExportVector m') (Condensation.component G
          R) ∧
    ∀ S ∈ Condensation.component G R,
      componentOccupancy (G.diversityMean G.diversityExportVector m) (Condensation.component G R) S
          =
        componentOccupancy (G.diversityMean G.diversityExportVector m') (Condensation.component G R)
            S
            := by
  exact G.diversityFrozen_local m m' R hmC

/-- **E-IV-19(b)** (IV.19 (b), re-charges). `γ_D·e^h` for any real `h` and
`γ_D + δ` for any `δ ≥ 0` are positive charges on `G_cut` (data charges: fixed functions of the
productions).

Reading: `h` and `δ` are production functions (a constant is the special case); being *data* is
definitional for a fixed production function (IV.D6) and has no further content.

Widened: productivity is not read. -/
theorem diversityFrozen_recharge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) :
    (∀ h : G.ProdFun, (Condensation.cutGraph G).IsPositiveCharge
      (fun R p => G.diversityCharge R p * Real.exp (h R p))) ∧
    ∀ δ : G.ProdFun, (∀ R (p : G.Production R), 0 ≤ δ R p) →
      (Condensation.cutGraph G).IsPositiveCharge (fun R p => G.diversityCharge R p + δ R p) := by
  exact G.diversityFrozen_recharge

/-- WITNESS grammar of IV.19(d): `R → c | ⟨S⟩`, `S → s₁ | s₂` — rule `0` is `R`
(production `0` is `c`, production `1` is `⟨S⟩`), rule `1` is `S`. -/
abbrev shortcutGrammar : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p = 1 ∧ S = 1 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- WITNESS mask of IV.19(d): on `shortcutGrammar`, `R` keeps both productions and `S` keeps only
`s₁`. -/
abbrev shortcutMask : ∀ R : Fin 2, Finset (shortcutGrammar.Production R) := fun R =>
  match R with
  | 0 => Finset.univ
  | 1 => {0}

/-- **E-IV-19(d)** (IV.19 (d); WITNESS that the Diversity charge is not data). The charge
read at the base of a skeleton and at the base of one of its masks differs: on
`R → c | ⟨S⟩`, `S → s₁ | s₂`, masking `S` to `s₁` moves the Diversity charge of `R → ⟨S⟩` from
`1/2` to `1`. Freezing is a choice, not a fact.

Reading: the mask is the admissible-mask skeleton `G.maskSub A` with its own base (IV.20(a)). -/
theorem witness_shortcutGrammar_maskSub_diversityCharge :
    shortcutGrammar.diversityCharge 0 1 = 1 / 2 ∧
    ∃ p : (shortcutGrammar.maskSub
        ⟨shortcutMask, FrozenChargeWitness.isKeptSet_shortcutMask⟩).Production 0, p.1 = 1 ∧
      (shortcutGrammar.maskSub
        ⟨shortcutMask, FrozenChargeWitness.isKeptSet_shortcutMask⟩).diversityCharge 0 p = 1 := by
  exact FrozenChargeWitness.shortcut_maskWitness

/-- **E-IV-19(e)** (IV.19 (e); WITNESS: cut, not priced-in). Pricing `G` itself at `γ_D`
with below-references priced in does not reproduce `P_D`: on `A → a | ⟨T⟩⟨A⟩⟨A⟩`,
`T → t₁ | … | t₄`, the base has `Γ̄_D(A) = (11 + √185)/16 ≈ 1.5376`, stay probability `≈ 0.2312`;
the priced-in solve has `Γ̄(A) = (7 + √369)/16 ≈ 1.6381`, stay probability `≈ 0.1810`. Every
re-solve at the Diversity charge is on `G_cut`, drawn on `G`.

Reading: the grammar is the one of IV.16(b), `tripleGrammar`.
Reading: the priced-in solve is the from-zero solve of `G` at `(γ_D, 𝟙)` and its output (`chart`);
decimals are intervals of half a unit in the last digit; "every re-solve … is on `G_cut`" is the
rule this witness motivates, not a separate claim. -/
theorem witness_tripleGrammar_chart_ne_diversityBase_rows :
    tripleGrammar.diversityBase.solvedCharge 0 = (11 + Real.sqrt 185) / 16 ∧
    |tripleGrammar.diversityBase.solvedCharge 0 - 1.5376| < 0.00005 ∧
    |tripleGrammar.diversityBase.rows 0 1 - 0.2312| < 0.00005 ∧
    tripleGrammar.chargedLfp tripleGrammar.diversityCharge
        tripleGrammar.equalShares 0 =
      (7 + Real.sqrt 369) / 16 ∧
    |tripleGrammar.chargedLfp tripleGrammar.diversityCharge
        tripleGrammar.equalShares 0 - 1.6381| < 0.00005 ∧
    |tripleGrammar.chart tripleGrammar.diversityCharge tripleGrammar.equalShares 0 1 -
        0.1810| < 0.00005 ∧
    tripleGrammar.chart tripleGrammar.diversityCharge tripleGrammar.equalShares ≠
      tripleGrammar.diversityBase.rows := by
  exact FrozenChargeWitness.triple_cutWitness

/-! ### IV.20 — masks and structure at the Diversity family -/

/-- **E-IV-20(a)** (IV.20 (a), masks at the Diversity family). *Admissible mask — solves a new
base.* If the preconditioned masked skeleton `G_A` passes the gate (every rule the start `s` still
reaches in `G_A` is productive), a new base is solved on its cut at equal shares,
its exports re-read and frozen: the Diversity export vector of the preconditioned `G_A` at `𝟙`
exists and is unique, its charge lies in `(0,1]`, and its base law is proper, strictly positive and
subcritical. IV.1–IV.19 hold there with the preconditioned `G_A` in place of `G`.
Reading: "IV.1–IV.19 hold there" has no separate Lean content — those statements are universally
quantified over skeletons, and the preconditioned `G_A` is one; what is stated is that the new
base is the base OF the preconditioned `G_A` (`(G.maskSub A).precondition s`, solved on its own
cut at equal shares), not a restriction of `B_D`.
Reading: "passes the gate (I.23(b),(c))" is `hgate` (every rule of `G_A` reachable from `s` in
`G_A` is productive in `G_A`); a rule the mask cuts off from `s` is an
orphan, pruned by the preconditioning (VII.9(b)), never a ground for refusal.

Widened: productivity of `G` is not read. -/
theorem diversityBase_maskSub_precondition_safe {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    :
    (∃! pool : {R : V // R ∈ (G.maskSub A).reachSet s} → ℝ,
      ((G.maskSub A).precondition s).IsDiversityExportVector
        ((G.maskSub A).precondition s).equalShares pool) ∧
    ((G.maskSub A).precondition s).IsDiversityExportVector
      ((G.maskSub A).precondition s).equalShares ((G.maskSub A).precondition
          s).diversityExportVector ∧
    (∀ R (p : ((G.maskSub A).precondition s).Production R),
      0 < ((G.maskSub A).precondition s).diversityCharge R p ∧
        ((G.maskSub A).precondition s).diversityCharge R p ≤ 1) ∧
    ((G.maskSub A).precondition s).IsProperLaw
      ((G.maskSub A).precondition s).diversityBase.rows ∧
    ((G.maskSub A).precondition s).IsPositiveLaw
      ((G.maskSub A).precondition s).diversityBase.rows ∧
    ((G.maskSub A).precondition s).IsSubcriticalLaw
      ((G.maskSub A).precondition s).diversityBase.rows := by
  exact ⟨Skeleton.existsUnique_isDiversityExportVector ((G.maskSub A).precondition s)
      ((G.maskSub A).precondition s).equalShares,
      Skeleton.isDiversityExportVector_diversityExportVectorAt ((G.maskSub A).precondition s)
      ((G.maskSub A).precondition s).equalShares,
      Skeleton.diversityCharge_mem_Ioc_maskPrecondition G s A hgate,
      Skeleton.isProperLaw_diversityBase_maskPrecondition G s A hgate,
      Skeleton.isPositiveLaw_diversityBase_maskPrecondition G s A hgate,
      Skeleton.isSubcriticalLaw_diversityBase_maskPrecondition G s A hgate⟩

/-- **E-IV-20(b)** (IV.20 (b)). A mask can change the condensation: if the mask removes every stay
of a rule `R`, then for the mask's productions the component of `R` is the singleton `{R}` and is
acyclic. So a rule of a cyclic component of `G` lies in an acyclic one after the mask, and if its
component had other rules it is cut off from them. The charge of the new base can move
(`diversityCharge_lt_maskSub_of_terminal`).
Reading: "removing every stay along a cycle splits a component or makes it acyclic" is stated at a
rule all of whose stays the mask removes. A mask that splits a component and leaves part of it
cyclic is `witness_maskSplitGrammar_component_maskSub`.
Reading: the mask is any family `A` of productions (it may leave a rule with none; no gate is
read), and the condensation of `G_A` is read through the reach relation along `A`,
`CountFlow.UsedReaches G (fun T q => q ∈ A T)` (reflexive, stepping along productions of `A`), so
no masked grammar is formed: "the component of `R` is `{R}`" is that a rule `R` reaches along `A`
and that reaches `R` back along `A` is `R`; "acyclic" is that no production of `A R` references a
rule that reaches `R` along `A`.
Reading: the kept productions of `R` reference only rules outside `C_G(R)`, which cannot reach back
into `C_G(R)`; that is why `R` is alone and acyclic for `A`.

Widened: productivity of `G`, the start rule `s` with
the mask's gate condition, and the cyclicity of the component of `R` are not read. -/
theorem component_maskSub_eq_singleton_of_forall_not_isStay {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (A : ∀ R, Finset (G.Production R)) (R : V)
    (hmask : ∀ p : G.Production R, p ∈ A R → ¬ Condensation.IsStay G R p) :
    (∀ S, CountFlow.UsedReaches G (fun T q => q ∈ A T) R S →
      CountFlow.UsedReaches G (fun T q => q ∈ A T) S R → S = R) ∧
    ∀ p ∈ A R, ∀ T, G.mult R p T ≠ 0 → ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) T R := by
  exact Skeleton.keptComponent_eq_singleton_of_forall_not_isStay G A R hmask

/-- **Witness for IV.20(b), the split arm.** `R → ⟨S⟩ | a`, `S → ⟨R⟩ | ⟨T⟩`, `T → ⟨S⟩ | b`
(rules `0, 1, 2`; production `0` of each rule is its first listed production). One cyclic
component `{R, S, T}`. -/
abbrev maskSplitGrammar : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 0 then 1
    else if R = 1 ∧ p.val = 1 ∧ S = 2 then 1
    else if R = 2 ∧ p.val = 0 ∧ S = 1 then 1
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The mask of the split witness: delete `S → ⟨T⟩` (rule `1`, production `1`), keep the rest. -/
def maskSplitWitnessMask : ∀ R, Finset (maskSplitGrammar.Production R) :=
  fun R => if R = 1 then {(0 : Fin 2)} else Finset.univ

/-- **E-IV-20(b, witness)** (IV.20 (b), witness). A mask can split a component: on
`maskSplitGrammar` the three rules form one cyclic component; the mask deleting the production `S →
⟨T⟩` (rule `1`, production `1`) and keeping every other production leaves `{R, S}` cyclic and makes
`T` a component of its own, acyclic. -/
theorem witness_maskSplitGrammar_component_maskSub :
    Condensation.component maskSplitGrammar 0 = {0, 1, 2} ∧
    Condensation.component (maskSplitGrammar.maskSub
      ⟨maskSplitWitnessMask, Skeleton.isKeptSet_maskSplitWitnessMask⟩) 0 = {0, 1} ∧
    Condensation.component (maskSplitGrammar.maskSub
      ⟨maskSplitWitnessMask, Skeleton.isKeptSet_maskSplitWitnessMask⟩) 2 = {2} ∧
    Condensation.IsAcyclicComponent (maskSplitGrammar.maskSub
      ⟨maskSplitWitnessMask, Skeleton.isKeptSet_maskSplitWitnessMask⟩) 2 := by
  exact Skeleton.maskSplitWitness_component

/-- **E-IV-20(c)** (IV.20 (c), first clause).
Surviving exits of a rule stand, in the new base, in the ratio of `G_A`'s varieties (not `G`'s).
Reading: this is exit balancing at depth (IV.7(a)) read at the restriction of `G` along the
family `A` at the start `s` (`G.restrictToKept A s hs`): the rules the start reaches along the
productions of `A` that derive within `A`, each with those productions. It is formed under `hs`,
the start derives within `A`, and is productive by construction. It is the new
base's skeleton of E-IV-20(a) written as a restriction: when `A` is a kept set passing that gate
(`hgate`), every production of `A` at a rule the start reaches in `G_A` derives within
`A`, so the restriction keeps the rules and productions of `(G.maskSub A).precondition s`. The
tie to E-IV-20(a) is the library isomorphism `maskStepIso`: for a kept set `K` whose mask is not
refused at `s` (`h`), the restriction of `G` along `K` at `s` (`G.maskStep K s h`) and the
preconditioned masked skeleton `(G.maskSub K).precondition s` are isomorphic skeletons, by an
isomorphism that keeps the start, matches the rules through `maskPresentation` and keeps the
productions; this statement does not read it. `R` is a rule of the restriction, and its exits
are those of the restriction; "not `G`'s" is the content of
`diversityCharge_lt_maskSub_of_terminal`, which shows the varieties move.

Widened: productivity of `G` is not read. -/
theorem diversityBase_maskSub_precondition_rows_div_of_isExit {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    (A : ∀ R, Finset (G.Production R)) (hs : G.IsMaskProductive A s)
    (R : {R : V // R ∈ G.keptReachSet A s hs})
    (p p' : (G.restrictToKept A s hs).Production R)
    (hp : Condensation.IsExit (G.restrictToKept A s hs) R p)
    (hp' : Condensation.IsExit (G.restrictToKept A s hs) R p') :
    (G.restrictToKept A s hs).diversityBase.rows R p /
        (G.restrictToKept A s hs).diversityBase.rows R p' =
      (∏ S, (G.restrictToKept A s hs).derivationDiversity
          (G.restrictToKept A s hs).diversityBase.rows S ^
          (G.restrictToKept A s hs).mult R p S) /
        ∏ S, (G.restrictToKept A s hs).derivationDiversity
          (G.restrictToKept A s hs).diversityBase.rows S ^
          (G.restrictToKept A s hs).mult R p' S := by
  exact Skeleton.diversityBase_rows_div_of_isExit _
    (Skeleton.restrictToKept_isPreconditioned_productive G A hs).2 hp hp'

/-- **E-IV-20(c, witness)** (IV.20 (c), witness). The varieties move: masking a rule `S` all of
whose `n_S ≥ 2` productions are terminal down to one of them drops `eff(S)` from `n_S` to `1` and
raises the charge of every production referencing `S` from outside its component whose other
references from outside the component do not reach `S`. At a production with a
reference to another rule that reaches `S`, as in `T → ⟨S⟩⟨U⟩` with `U` reaching `S`, the
charge can fall (`witness_maskLowerGrammar_diversityCharge_lt`).
Reading: in use `S` is an acyclic rule below a cyclic one; the arithmetic needs only that `S` is
terminal with `n_S ≥ 2` and that the mask touches nothing else, so no cyclic context is assumed.
Reading: the mask keeps everything but `S`'s productions, of which it keeps exactly one; a kept
production `q` of `G` is the production `⟨q, hq⟩` of `G_A`. -/
theorem diversityCharge_lt_maskSub_of_terminal {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hG : G.Productive) (A : G.KeptSet) (S : V)
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = 0) (hn : 2 ≤ G.n S) (p₀ : G.Production
        S)
    (hAS : A S = {p₀}) (hAother : ∀ T, T ≠ S → A T = Finset.univ) :
    G.diversityExportVector S = (G.n S : ℝ) ∧ (G.maskSub A).diversityExportVector S = 1 ∧
    ∀ T (q : G.Production T) (hq : q ∈ A T), S ∉ Condensation.component G T → G.mult T q S ≠ 0 →
      (∀ U, U ≠ S → U ∉ Condensation.component G T → G.mult T q U ≠ 0 → ¬ G.Reach U S) →
      G.diversityCharge T q < (G.maskSub A).diversityCharge T ⟨q, hq⟩ := by
  exact G.diversityCharge_lt_maskSub_of_terminal hG A S hterm hn p₀ hAS hAother

/-- **Witness for IV.20(c), a charge that falls** (local to this file). `T → ⟨S⟩⟨U⟩`,
`U → ⟨S⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩`, `S → s₁ | s₂`, `X → x₁ | … | x₆` (rules `T = 0`,
`U = 1`, `S = 2`, `X = 3`; productions numbered in the order written; terminals are not modelled).
-/
abbrev maskLowerGrammar : Skeleton (Fin 4) where
  Production := fun R => Fin (if R = 0 then 1 else if R = 1 then 3 else if R = 2 then 1 + 1 else 6)
  eFin := fun _ => inferInstance
  nonempty := fun R => ⟨⟨0, by split_ifs <;> omega⟩⟩
  mult := fun R p S =>
    if R = 0 then (if S = 1 ∨ S = 2 then 1 else 0)
    else if R = 1 then (if S = 3 then 3 else if p.val = 0 then (if S = 2 then 1 else 0)
      else if S = 1 then 1 else 0)
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The mask of `maskLowerGrammar`: keep `s₁` alone at `S` (rule `2`), and everything elsewhere. -/
def maskLowerWitnessMask : ∀ R, Finset (maskLowerGrammar.Production R) :=
  fun R => if h : R = 2 then {⟨0, by subst h; simp⟩} else Finset.univ

/-- **E-IV-20(c, witness), a charge that falls** (IV.20 (c), witness). On `maskLowerGrammar` the
production `T → ⟨S⟩⟨U⟩` references `S` and also `U`, which reaches `S`. Masking `S` down to one of
its two productions drops `eff(S)` from `2` to `1`, and `eff(U)` rises from `23328` to more than
`46656`, so the charge `1/(eff(S) eff(U))` of the production of `T` falls below its value
`6⁻⁶ = 1/46656`.

Reading: `eff` is the export vector of the full skeleton and of the masked one; the mask is
`maskLowerWitnessMask`, a kept set by `MaskChargeLowerWitness.isKeptSet_mask`. The masked export of
`U` is stated by its closed form, `2^{3√3} · 3^{7√3/2} · (1 + √3)^{√3 − 1}` written as an
exponential, and by the bound the charge needs. Its decimal value, about `59720.5`, is not stated.
-/
theorem witness_maskLowerGrammar_diversityCharge_lt :
    maskLowerGrammar.diversityExportVector 2 = 2 ∧
    (maskLowerGrammar.maskSub ⟨maskLowerWitnessMask,
      MaskChargeLowerWitness.isKeptSet_mask⟩).diversityExportVector 2 = 1 ∧
    maskLowerGrammar.diversityExportVector 1 = 23328 ∧
    (maskLowerGrammar.maskSub ⟨maskLowerWitnessMask,
      MaskChargeLowerWitness.isKeptSet_mask⟩).diversityExportVector 1 =
      Real.exp (√3 * (3 * Real.log 2 + 7 / 2 * Real.log 3) + (√3 - 1) * Real.log (1 + √3)) ∧
    (46656 : ℝ) < (maskLowerGrammar.maskSub ⟨maskLowerWitnessMask,
      MaskChargeLowerWitness.isKeptSet_mask⟩).diversityExportVector 1 ∧
    maskLowerGrammar.diversityCharge 0 (0 : Fin 1) = (6 : ℝ)⁻¹ ^ 6 ∧
    ∀ p, (maskLowerGrammar.maskSub ⟨maskLowerWitnessMask,
      MaskChargeLowerWitness.isKeptSet_mask⟩).diversityCharge 0 p < (6 : ℝ)⁻¹ ^ 6 := by
  exact MaskChargeLowerWitness.maskSub_diversityCharge_lt

/-- **E-IV-20(d)** (IV.20 (d)). *Mask as restriction — no new base.* A closed face of the share
simplex keeps the frozen `γ_D` as a data charge on the restriction `(G_cut)_A` of the cut of `G`: if
the preconditioned `G_A` passes the gate the restriction is safe — proper, strictly positive and
subcritical on the preconditioned `G_A` — and surviving exits stand in the ratio of `eff_D` of `G`
times their share ratio.
Reading: the restriction is `(Condensation.cutGraph G).maskSub A`, whose productions are those `G_A`
keeps; the charge on it is `γ_D` read through the mask (`fun R p => γ_D R p.1`), a data charge (no
new base is solved).
Reading: "its cut law on `G_A` is subcritical" reads the rows of that restriction on the
preconditioned `G_A` (`(G.maskSub A).precondition s`, through `R ↦ R.1`; the Production types
coincide); the shares are read on the preconditioned `G_A` (I.D13): `m` is any family on `G_A`
whose restriction to the rules the start reaches is a share vector of
`(G.maskSub A).precondition s` — its values at orphans are discarded (they do not enter the rows
at rules the start reaches, the cut's references from such a rule staying among them);
"surviving exits" are the productions kept by the mask that are exits of `G`, at rules the start
reaches.
Reading: "a closed face of the share simplex (a boundary point of a share estimate, I.24)" is what
the mask models; the Lean content is the mask.

Widened: productivity of `G` is not read. -/
theorem maskSub_cut_chart_safe_exitRatio {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (m : (G.maskSub A).ProdFun)
    (hm : ((G.maskSub A).precondition s).IsShareVector ((G.maskSub A).restrictProdFun s m)) :
    ((Condensation.cutGraph G).maskSub A).IsPositiveCharge (fun R p => G.diversityCharge R p.1) ∧
    ((G.maskSub A).precondition s).IsProperLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R.1 p) ∧
    ((G.maskSub A).precondition s).IsPositiveLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R.1 p) ∧
    ((G.maskSub A).precondition s).IsSubcriticalLaw (fun R p =>
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R.1 p) ∧
    ∀ R (p p' : (G.maskSub A).Production R), (G.maskSub A).Reach s R →
      Condensation.IsExit G R p.1 → Condensation.IsExit G R p'.1 →
      ((Condensation.cutGraph G).maskSub A).chart (fun R p => G.diversityCharge R p.1) m R p /
          ((Condensation.cutGraph G).maskSub A).chart
            (fun R p => G.diversityCharge R p.1) m R p' =
        (m R p / m R p') *
          (Condensation.below G G.diversityExportVector R p.1 /
            Condensation.below G G.diversityExportVector R p'.1) := by
  exact ⟨fun R p => G.diversityCharge_pos R p.1,
    (Skeleton.maskSub_cut_chart_safe G s A hgate m hm).1,
    (Skeleton.maskSub_cut_chart_safe G s A hgate m hm).2.1,
    (Skeleton.maskSub_cut_chart_safe G s A hgate m hm).2.2,
    fun R p p' hR hp hp' =>
      Skeleton.maskSub_cut_chart_div_eq_of_isExit G s A hgate m hm R p p' hR hp hp'⟩

/-! **IV.20′** ("a skeleton change confined to a sub-space entered only through one rule changes
nothing outside it if it keeps that rule's export") is stated as
`diversityBase_maskSub_precondition_confined` at the end of this file (the mask of IV.20(a) read
through `diversity_subskeleton_abstraction`'s sub-space); that a change of condensation changes the
cut and the charge of the new base is `component_maskSub_eq_singleton_of_forall_not_isStay` and
`diversityBase_maskSub_precondition_rows_div_of_isExit` with their witnesses. -/

/-! ### IV.21 — certified exports in interval form; IV.22 — the Diversity and unit
accountings on an acyclic part -/

/-- **E-IV-21(a)** (IV.21 (a)). Work bottom-up over the condensation at
equal shares. Let `C = C(R₀)` be a component and suppose certified intervals
`eff̲(S) ≤ eff_D(S) ≤ eff̄(S)` at every rule `S` strictly below `C` (none at a bottom component).
Then on the productions of `C`, `γ_D(p) ∈ [γ̲(p), γ̄(p)]` with
`γ̲(p) := 1/Π_{S∉C} eff̄(S)^{c_p(S)}` and `γ̄(p) := 1/Π_{S∉C} eff̲(S)^{c_p(S)}`: the charge is
antitone in the export vector (IV.D2).

Reading: the interval ends are two export vectors `effLo, effHi : V → ℝ`, hypothesised only at the
rules strictly below `C` (`Condensation.StrictlyBelow G S R₀`; vacuous at a bottom component); the
lower ends are positive, since `γ̄` divides by them. `γ̲ = γ_{eff̄}` and `γ̄ = γ_{eff̲}` are the
Diversity charge at an export vector, `Condensation.charge G effHi` and
`Condensation.charge G effLo` (on `C` they read the export vector only strictly below `C`, and a
zero multiplicity contributes the factor one).

Widened: productivity is not read. -/
theorem diversityCharge_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S) :
    ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
      Condensation.charge G effHi R p ≤ G.diversityCharge R p ∧
        G.diversityCharge R p ≤ Condensation.charge G effLo R p := by
  exact DiversityEnclosure.diversityCharge_enclosure G R₀ effLo effHi hbelow

/-- **E-IV-21(b)** (IV.21 (b)). *The component's solved charges.* With
the certified intervals below `C = C(R₀)` of E-IV-21(a): a subsolution `Γ̄^lo` of `C`'s component
system at `γ̲` and a supersolution `Γ̄^hi` at `γ̄` (I.11) bracket the base,
`Γ̄^lo ≤ Γ̄_D|_C ≤ Γ̄^hi`, since the operator is nondecreasing in the charge (I.9(e)): a subsolution
at `γ̲` is one at `γ_D` and a supersolution at `γ̄` is one at `γ_D`.

Reading: `C`'s component system is the operator of the cut skeleton `Condensation.cutGraph G` at
equal shares read at the rules of `C` (the cut keeps only the references of a rule into its own
component, so at a rule of `C` the operator reads a state on `C` only, and the charge on the
productions of `C` only); a subsolution (`Skeleton.IsSubsolutionOn`) is a state `≥ 0` on `C` with
`x ≤ Φ(x)` at every rule of `C`, a supersolution (`Skeleton.IsSupersolutionOn`) one with
`Φ(y) ≤ y` there — the values off `C` are not read. `Γ̄_D` is the base's solved
charges `G.diversityBase.solvedCharge`. Such states come from the check of a trial state in III.7
and from the iterates from `0` in III.8. -/
theorem diversityChargedLfp_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y) :
    (Condensation.cutGraph G).IsSubsolutionOn G.diversityCharge G.equalShares
      (Condensation.component G R₀) x ∧
    (Condensation.cutGraph G).IsSupersolutionOn G.diversityCharge G.equalShares
      (Condensation.component G R₀) y ∧
    ∀ R ∈ Condensation.component G R₀,
      x R ≤ G.diversityBase.solvedCharge R ∧ G.diversityBase.solvedCharge R ≤ y R := by
  exact DiversityEnclosure.diversityChargedLfp_enclosure G hG R₀ effLo effHi
      hbelow x y hx hy

open DiversityEnclosure in
/-- **E-IV-21(c)** (IV.21 (c)). *The exports.* With the intervals below
`C = C(R₀)` of E-IV-21(a) and the bracket `Γ̄^lo ≤ Γ̄_D|_C ≤ Γ̄^hi` of E-IV-21(b): the rows
`P(p|R) = Γ̄(R)/(n_R Γ̄(p))`, the stay gains `g(p) = ln(Γ̄(p)/γ(p))`, the walk counts
`N_walk(R) = n_R/Γ̄(R)` and the component's mean matrix lie in explicit intervals read from (a) and
(b); whenever some `z > 0` with `M̄_C z < z` is exhibited for the upper mean matrix, the ledger
IV.5(a) with the sign-split interval inverse (`(I − M̲_C)^{-1} ≤ (I − M_C)^{-1} ≤ (I − M̄_C)^{-1}`
entrywise, applied to the positive and negative parts of the source vector separately) gives
certified `eff̲ ≤ eff_D ≤ eff̄` on `C`.

Reading: the explicit intervals are written out, with
`γ̲_{Γ̄^lo}(p) = γ̲(p) + Σ_{S∈C} c_p(S)Γ̄^lo(S)` and
`γ̄_{Γ̄^hi}(p) = γ̄(p) + Σ_{S∈C} c_p(S)Γ̄^hi(S)` (the cut skeleton's production charges at the
bracket): rows `[Γ̄^lo(R)/(n_R γ̄_{Γ̄^hi}(p)), Γ̄^hi(R)/(n_R γ̲_{Γ̄^lo}(p))]` — the library bracket
rows `bracketLower` at `γ̄` and `bracketUpper` at `γ̲` of the cut skeleton at equal shares; stay
gains `[ln(1 + inSum_{Γ̄^lo}(p)/γ̄(p)), ln(1 + inSum_{Γ̄^hi}(p)/γ̲(p))]` (`g = ln(1 + inSum/γ)`);
walk counts `[n_R/Γ̄^hi(R), n_R/Γ̄^lo(R)]`; the mean matrix on `C × C` between the bracket matrices
`bracketMatrixLower` at `γ̄` and `bracketMatrix` at `γ̲` (`M̲`, `M̄`). The source of the ledger at
equal shares is `ln N_walk + P·g` (the share term vanishes), bracketed by
`b̲ = ln n_R/Γ̄^hi + P̲·g̲` and `b̄ = ln n_R/Γ̄^lo + P̄·ḡ`; the sign split is
`ln eff_D ≥ (I − M̲_C)^{-1} b̲⁺ − (I − M̄_C)^{-1} b̲⁻` and
`ln eff_D ≤ (I − M̄_C)^{-1} b̄⁺ − (I − M̲_C)^{-1} b̄⁻` on `C`, each inverse the Neumann solve of the
block on `C`; `eff̲`, `eff̄` are their exponentials. "`M̄_C z < z`" is read on the rules of `C`,
`z > 0` on `C`.
Reading: `Γ̄^lo > 0` on `C` is assumed (the walk-count interval and `eff̄` are finite reals only
then); it loses nothing, since the maximum of a subsolution and the constant least charge of `C` at
`γ̲` is again a subsolution (`max_subsolution_on_leastCharge`).
Reading: `stayGainEnd G γ u` is the stay gain `ln(1 + inSum_u/γ)` read at the charge `γ` and the
state `u`; `logExportEndLower` and `logExportEndUpper` are the two right-hand sides of the sign
split, on `C`. -/
theorem diversityExport_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y)
    (hxpos : ∀ S ∈ Condensation.component G R₀, 0 < x S) :
    let C := Condensation.component G R₀
    let γlo : G.ProdFun := Condensation.charge G effHi
    let γhi : G.ProdFun := Condensation.charge G effLo
    let meanLo : Matrix V V ℝ :=
      (Condensation.cutGraph G).bracketMatrixLower γhi G.equalShares x y
    let meanHi : Matrix V V ℝ := (Condensation.cutGraph G).bracketMatrix γlo G.equalShares x y
    -- the rows
    (∀ R ∈ C, ∀ p : G.Production R,
      (Condensation.cutGraph G).bracketLower γhi G.equalShares x y R p ≤
          G.diversityBase.rows R p ∧
        G.diversityBase.rows R p ≤
          (Condensation.cutGraph G).bracketUpper γlo G.equalShares x y R p) ∧
    -- the stay gains
    (∀ R ∈ C, ∀ p : G.Production R,
      stayGainEnd G γhi x R p ≤ G.stayGain G.diversityExportVector G.equalShares R p ∧
        G.stayGain G.diversityExportVector G.equalShares R p ≤ stayGainEnd G γlo y R p) ∧
    -- the walk counts
    (∀ R ∈ C,
      Condensation.walkCount G y R ≤ Condensation.walkCount G G.diversityBase.solvedCharge R ∧
        Condensation.walkCount G G.diversityBase.solvedCharge R ≤ Condensation.walkCount G x R) ∧
    -- the component's mean matrix
    (∀ R ∈ C, ∀ S ∈ C,
      meanLo R S ≤ G.diversityBase.mean R S ∧ G.diversityBase.mean R S ≤ meanHi R S) ∧
    -- the certified exports
    ((∃ z : V → ℝ, (∀ S ∈ C, 0 < z S) ∧ ∀ R ∈ C, ∑ S ∈ C, meanHi R S * z S < z R) →
      ∀ R ∈ C,
        Real.exp (logExportEndLower G C γlo γhi x y R) ≤ G.diversityExportVector R ∧
          G.diversityExportVector R ≤ Real.exp (logExportEndUpper G C γlo γhi x y R)) := by
  exact DiversityEnclosure.diversityExport_enclosure G hG R₀ effLo effHi hbelow x y hx hy
    hxpos

open DiversityEnclosure in
/-- **E-IV-21(d)** (IV.21 (d)). *Tightening.* As the component solves tighten (`Γ̄^hi − Γ̄^lo → 0`
at every component, bottom-up), every interval shrinks to its point and some `z` exists at every
component: inexact component solves bracket the Diversity base to any tolerance, with a certificate
from some step on.

Reading: stated as the step at one component `C = C(R₀)`, which composes bottom-up over the
condensation (induction on closure size: its conclusions on `C` are the hypotheses `hbelow`,
`hbelow_tight` of every component above, a bottom component having none). Along a sequence of
steps `k`: certified intervals below `C` whose widths tend to zero, and at each step a subsolution
`Γ̄^lo_k` at `γ̲_k` and a supersolution `Γ̄^hi_k` at `γ̄_k` of `C`'s component system (as in
E-IV-21(b)) with `Γ̄^hi_k − Γ̄^lo_k → 0` on `C`. "Every interval shrinks to its point": both ends of
each interval of E-IV-21(a)–(c) — charges, solved charges, rows, stay gains, walk counts,
mean-matrix entries, exports — tend to the base's value; "some `z` exists" holds from some step on.
The ends are the formulas of E-IV-21(c) at step `k`.
Reading: `BothEndsTendTo lo hi c` says that the lower ends `lo k` and the upper ends `hi k` both
tend to `c`; `stayGainEnd G γ u` is the stay gain `ln(1 + inSum_u/γ)` read at the charge `γ` and the
state `u`; `logExportEndLower` and `logExportEndUpper` are the sign-split Neumann solves of
E-IV-21(c) on `C`, whose exponentials are the ends of the exports.
Reading: the statement is over exact reals and asserts nothing about rounding. -/
theorem diversityExport_enclosure_tendsto {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (R₀ : V) (effLo effHi : ℕ → V → ℝ)
    (hbelow : ∀ k S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo k S ∧ effLo k S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi k S)
    (hbelow_tight : ∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => effHi k S - effLo k S) atTop (𝓝 0))
    (x y : ℕ → V → ℝ)
    (hx : ∀ k, (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G (effHi k))
      G.equalShares (Condensation.component G R₀) (x k))
    (hy : ∀ k, (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G (effLo k))
      G.equalShares (Condensation.component G R₀) (y k))
    (htight : ∀ R ∈ Condensation.component G R₀, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) :
    let C := Condensation.component G R₀
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    let meanLo : ℕ → Matrix V V ℝ := fun k =>
      (Condensation.cutGraph G).bracketMatrixLower (γhi k) G.equalShares (x k) (y k)
    let meanHi : ℕ → Matrix V V ℝ := fun k =>
      (Condensation.cutGraph G).bracketMatrix (γlo k) G.equalShares (x k) (y k)
    -- the charges
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo (fun k => γlo k R p) (fun k => γhi k R p) (G.diversityCharge R p)) ∧
    -- the solved charges
    (∀ R ∈ C,
      BothEndsTendTo (fun k => x k R) (fun k => y k R) (G.diversityBase.solvedCharge R)) ∧
    -- the rows
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo
        (fun k => (Condensation.cutGraph G).bracketLower (γhi k) G.equalShares (x k) (y k) R p)
        (fun k => (Condensation.cutGraph G).bracketUpper (γlo k) G.equalShares (x k) (y k) R p)
        (G.diversityBase.rows R p)) ∧
    -- the stay gains
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo (fun k => stayGainEnd G (γhi k) (x k) R p)
        (fun k => stayGainEnd G (γlo k) (y k) R p)
        (G.stayGain G.diversityExportVector G.equalShares R p)) ∧
    -- the walk counts
    (∀ R ∈ C,
      BothEndsTendTo (fun k => Condensation.walkCount G (y k) R)
        (fun k => Condensation.walkCount G (x k) R)
        (Condensation.walkCount G G.diversityBase.solvedCharge R)) ∧
    -- the component's mean matrix
    (∀ R ∈ C, ∀ S ∈ C,
      BothEndsTendTo (fun k => meanLo k R S) (fun k => meanHi k R S)
        (G.diversityBase.mean R S)) ∧
    -- a certificate from some step on
    (∀ᶠ k in atTop, ∃ z : V → ℝ, (∀ S ∈ C, 0 < z S) ∧
      ∀ R ∈ C, ∑ S ∈ C, meanHi k R S * z S < z R) ∧
    -- the exports
    ∀ R ∈ C,
      BothEndsTendTo
        (fun k => Real.exp (logExportEndLower G C (γlo k) (γhi k) (x k) (y k) R))
        (fun k => Real.exp (logExportEndUpper G C (γlo k) (γhi k) (x k) (y k) R))
        (G.diversityExportVector R) := by
  exact DiversityEnclosure.diversityExport_enclosure_tendsto G hG R₀ effLo effHi hbelow
    hbelow_tight x y hx hy htight

/-- **The total size carried by a production** `p` of a rule `R`: the node counts (production
applications) of the derivations from `R` whose root production is `p`, summed,
`T(p) = Σ_{τ ∈ Der(R), τ rooted at p} |τ|`. An abbreviation local to this file. Where `R` is acyclic
below, the derivations are finitely many and this is a finite sum; where the sum diverges, `tsum`
gives the junk value `0`. -/
noncomputable abbrev totalSizeThrough {V : Type*} [Fintype V] (G : Skeleton V) {R : V}
    (p : G.Production R) : ℝ :=
  ∑' τ : {τ : G.Derivation R // ∃ ch, τ = .node p ch}, (DerivationLaw.nodeCount τ.1 : ℝ)

/-- **E-IV-22(a)** (IV.22 (a), the Diversity instance of II.30 on acyclic parts). Let every rule
reachable from `R` be acyclic below. For a production `p` of a rule `R'` reachable from `R`, let
`T(p)` be the total size summed over the derivations from `R'` through `p` and `T(R') := Σ_p T(p)`.
Read the Diversity base's law (uniform on the derivations, IV.10(a)) in the unit accounting (II.30):
the cross shares are `m(p) = n_{R'}·T(p)/T(R')` — `n_{R'}` times the fraction of the rule's total
size carried by `p`.
Reading: "every rule reachable from `R` acyclic below" is `Condensation.IsAcyclicBelow G R` (the
down-closure of a reachable rule lies in that of `R`); "reachable from `R`" is
`Condensation.downClosure G R` (reflexive, IV.D7); `T(p)` is `totalSizeThrough G p`; the unit
accounting is the unit charge `G.unitCharge`, and the cross shares are the chart's read-off at the
base's rows, `G.chartInv G.unitCharge G.diversityBase.rows` (II.D15, as in E-II-30). -/
theorem chartInv_unitCharge_diversityBase_of_mem_downClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (hG : G.Productive) (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      G.chartInv G.unitCharge G.diversityBase.rows T p =
        (G.n T : ℝ) * totalSizeThrough G p / ∑ q : G.Production T, totalSizeThrough G q := by
  exact Skeleton.chartInv_unitCharge_diversityBase_of_mem_downClosure G hG R hR

/-- **E-IV-22(b)** (IV.22 (b)). *Agreement.* Let every rule reachable from `R` be acyclic below. The
Diversity base and the unit charge's equal-share pricing coincide on the reach of `R` iff at every
reachable rule every production carries the same total size.
Reading: "coincide on the reach of `R`" is equality of the base's rows `G.diversityBase.rows` and
the rows of the equal-share pricing at the unit charge on `G`, `G.chart G.unitCharge
G.equalShares`, at every production of every rule of `Condensation.downClosure G R`; "the same total
size" is equality of `totalSizeThrough G p` over the productions of the rule. -/
theorem diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hG : G.Productive) (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    (∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      G.diversityBase.rows T p = G.chart G.unitCharge G.equalShares T p) ↔
    ∀ T ∈ Condensation.downClosure G R, ∀ p q : G.Production T,
      totalSizeThrough G p = totalSizeThrough G q := by
  exact Skeleton.diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow
    G hG R hR

/-- WITNESS grammar of IV.22(c), equal sizes: `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b` — rule `0` is
`R` (production `0` is `⟨A⟩`, production `1` is `⟨B⟩`), rule `1` is `A`, rule `2` is `B`. -/
abbrev equalSizes : Skeleton (Fin 3) where
  Production := fun R => Fin (if R = 2 then 1 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ ((p.val = 0 ∧ S = 1) ∨ (p.val = 1 ∧ S = 2)) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-22(c, equal sizes)** (IV.22 (c), first witness; WITNESS that derivations of equal size do
not make the two accountings agree). On `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b` (acyclic below):
every derivation from `R` has size `2`, the totals are `4` (through `⟨A⟩`) and `2` (through `⟨B⟩`),
and the accountings disagree.
Reading: "the accountings disagree" is the negation of E-IV-22(b)'s left side on the reach of `R`;
a size is a node count (production applications). -/
theorem witness_equalSizes_not_rows_eq_chart :
    Condensation.IsAcyclicBelow equalSizes 0 ∧
    (∀ τ : equalSizes.Derivation 0, DerivationLaw.nodeCount τ = 2) ∧
    totalSizeThrough equalSizes (0 : equalSizes.Production 0) = 4 ∧
    totalSizeThrough equalSizes (1 : equalSizes.Production 0) = 2 ∧
    ¬ ∀ T ∈ Condensation.downClosure equalSizes 0,
      ∀ p : equalSizes.Production T,
        equalSizes.diversityBase.rows T p =
          equalSizes.chart equalSizes.unitCharge
            equalSizes.equalShares T p := by
  exact ⟨Skeleton.UnitReadingWitness.equalSizes_isAcyclicBelow,
      Skeleton.UnitReadingWitness.equalSizes_nodeCount,
      Skeleton.UnitReadingWitness.equalSizes_total_zero,
      Skeleton.UnitReadingWitness.equalSizes_total_one,
      Skeleton.UnitReadingWitness.equalSizes_not_rows_eq_chart⟩

/-- WITNESS grammar of IV.22(c), equal totals: `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`, `D → d`,
`B → b | b′` — rule `0` is `R` (production `0` is `⟨A⟩`, production `1` is `⟨B⟩`), rule `1` is
`A`, rule `2` is `B`, rule `3` is `C`, rule `4` is `D`. -/
abbrev equalTotals : Skeleton (Fin 5) where
  Production := fun R => Fin (if R = 0 ∨ R = 2 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if (R = 0 ∧ ((p.val = 0 ∧ S = 1) ∨ (p.val = 1 ∧ S = 2))) ∨ (R = 1 ∧ S = 3) ∨
        (R = 3 ∧ S = 4) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-22(c, equal totals)** (IV.22 (c), second witness; WITNESS that the two accountings can
agree where the derivations have different sizes). On `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`,
`D → d`, `B → b | b′` (acyclic below): the derivations through `⟨A⟩` have size `4` and those through
`⟨B⟩` size `2`, the totals are `4` and `4`, and the accountings agree.
Reading: "they agree" is E-IV-22(b)'s left side on the reach of `R`; a size is a node count
(production applications). -/
theorem witness_equalTotals_rows_eq_chart :
    Condensation.IsAcyclicBelow equalTotals 0 ∧
    (∀ τ : equalTotals.Derivation 0,
      (∃ ch, τ = .node (0 : equalTotals.Production 0) ch) →
        DerivationLaw.nodeCount τ = 4) ∧
    (∀ τ : equalTotals.Derivation 0,
      (∃ ch, τ = .node (1 : equalTotals.Production 0) ch) →
        DerivationLaw.nodeCount τ = 2) ∧
    totalSizeThrough equalTotals (0 : equalTotals.Production 0) = 4 ∧
    totalSizeThrough equalTotals (1 : equalTotals.Production 0) = 4 ∧
    ∀ T ∈ Condensation.downClosure equalTotals 0,
      ∀ p : equalTotals.Production T,
        equalTotals.diversityBase.rows T p =
          equalTotals.chart equalTotals.unitCharge
            equalTotals.equalShares T p := by
  exact ⟨Skeleton.UnitReadingWitness.equalTotals_isAcyclicBelow,
      Skeleton.UnitReadingWitness.equalTotals_nodeCount_zero,
      Skeleton.UnitReadingWitness.equalTotals_nodeCount_zero_one,
      Skeleton.UnitReadingWitness.equalTotals_total_zero,
      Skeleton.UnitReadingWitness.equalTotals_total_one,
      Skeleton.UnitReadingWitness.equalTotals_rows_eq_chart⟩

/-! ### IV.21(b)′, IV.21(e), IV.21(d)′ : a positive subsolution of a component system; the
bottom-up composition of the tightening step over the condensation; tightening by synchronous
iteration -/

/-- **E-IV-21(b)′, maxima of subsolutions of a component system** (IV.21(b)′; the fact by which
E-IV-21(c) may assume its subsolution positive). On the component system of `C = C(R₀)`, at a charge
positive on the productions of `C`: the pointwise maximum of two subsolutions is a subsolution; the
constant least charge on `C` is a subsolution; and the least charge on `C` is positive. Hence a
subsolution positive on `C` exists, above any given subsolution.
Reading: `C`'s component system is read as in E-IV-21(b): the operator of the cut skeleton
`Condensation.cutGraph G` at equal shares, at the rules of `C`; a subsolution is a state `≥ 0` on
`C` with `x ≤ Φ(x)` at every rule of `C` (`IsSubsolutionOn`; its values off `C` are not read).
Reading: the charge is any `γ` positive on the productions of the rules of `C`. In E-IV-21(c) it is
`γ̲ = γ_{eff̄}`, positive on `C` because the interval ends below are. Shares are equal, as
everywhere in IV.21. Widened: productivity is not assumed.
Reading: "the constant least charge on `C`" is stated for every constant `c ≥ 0` at most `γ` on
every production of every rule of `C` (the least charge is the largest such constant), with a third
conjunct: the least charge exists — a positive lower bound attained at a production of a rule of `C`
(every rule has a production). -/
theorem max_subsolution_on_leastCharge {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (R₀ : V) (γ : G.ProdFun)
    (hγ : ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R, 0 < γ R p) :
    let C := Condensation.component G R₀
    let Gc := Condensation.cutGraph G
    -- the maximum of two subsolutions is a subsolution
    (∀ x x' : V → ℝ, Gc.IsSubsolutionOn γ G.equalShares C x →
      Gc.IsSubsolutionOn γ G.equalShares C x' →
      Gc.IsSubsolutionOn γ G.equalShares C fun S => max (x S) (x' S)) ∧
    -- a constant at most the charge on `C` (the least charge) is a subsolution
    (∀ c : ℝ, 0 ≤ c → (∀ R ∈ C, ∀ p : G.Production R, c ≤ γ R p) →
      Gc.IsSubsolutionOn γ G.equalShares C fun _ => c) ∧
    -- the least charge on `C` exists and is positive
    ∃ c : ℝ, 0 < c ∧ (∀ R ∈ C, ∀ p : G.Production R, c ≤ γ R p) ∧ ∃ R ∈ C, ∃ p : G.Production R, γ R
        p = c := by
  exact ⟨DiversityEnclosure.max_subsolution_on G R₀
      Skeleton.isShareVector_equalShares.1 hγ,
    fun c hc hcγ => DiversityEnclosure.const_subsolution_on G R₀
      Skeleton.isShareVector_equalShares hγ c hc hcγ,
    DiversityEnclosure.exists_leastCharge_on G R₀ hγ⟩

open DiversityEnclosure DiversityIterationBrackets in
/-- **E-IV-21(e)** (IV.21 (e), the whole-base form of (d)). *Tightening, composed bottom-up.* Work
bottom-up over the condensation at equal shares. At every step `k` and every component `C`: the
certified intervals of the rules strictly below `C` at step `k` give the interval charges
`γ̲_k, γ̄_k` on `C` (E-IV-21(a)); a subsolution `Γ̄^lo_k` at `γ̲_k` and a supersolution `Γ̄^hi_k` at
`γ̄_k` of `C`'s component system are given (E-IV-21(b)); the export interval of `C` at step `k` is
read from them by E-IV-21(c). If the component solves tighten (`Γ̄^hi_k − Γ̄^lo_k → 0` at every
component), then every interval shrinks to its point — the charges, the solved charges, the rows,
the stay gains, the walk counts, the mean matrix of every component and the export interval of every
rule converge (both ends) to the base's values — and, from some step on, a certificate `z > 0` with
`M̄_{C,k} z < z` exists at every component and the export intervals of all rules enclose `eff_D`:
inexact component solves bracket the Diversity base to any tolerance, with a certificate at every
step from some step on.

Reading: one state per step carries the brackets of all components (`x k`, `y k`, read at the rules
of each component — the cut operator at a rule reads the state on its component only), so the
brackets are a subsolution and a supersolution at every rule (`Skeleton.IsSubsolution`,
`Skeleton.IsSupersolution`). The composed interval ends `effLo k`, `effHi k` are
characterised by the bottom-up equations: at every rule `R` they are the exponentials of the
sign-split Neumann formula of E-IV-21(c) on the block of `C(R)`, read from the ends at step `k`
(through `γ̲_k = γ_{effHi k}` and `γ̄_k = γ_{effLo k}`, which on the productions of `C(R)` read the
ends strictly below `C(R)` only) and from the step-`k` bracket. The equations are triangular over
the condensation, so they determine the ends from the brackets; `diversity_iterationBrackets` shows
that brackets meeting all the hypotheses exist. The formula is used at every step, also where a
component has no certificate yet; its value there is not certified (E-IV-21(c) certifies it only
with a certificate).
Reading: the certificate and the enclosure are stated from one step on for all the finitely many
components together. Positivity of `Γ̄^lo_k` is not assumed (as in E-IV-21(d)): the brackets
converge to `Γ̄_D > 0`, so it holds from some step on. The statement is over exact reals and asserts
nothing about rounding.
Reading: the whole-base form states every interval of E-IV-21(d) at every rule and adds the
enclosure `effLo k ≤ eff_D ≤ effHi k` from some step on (what makes the composed intervals
certified). The one-component step's hypotheses on the intervals below (`hbelow`, `hbelow_tight`
of E-IV-21(d)) are not assumed: here they are conclusions strictly below.
Reading: `BothEndsTendTo lo hi c` says that the lower ends `lo k` and the upper ends `hi k` both
tend to `c`; `stayGainEnd G γ u` is the stay gain `ln(1 + inSum_u/γ)` read at the charge `γ` and the
state `u`; `logEndLower` and `logEndUpper` at `R` are the sign-split Neumann solves of E-IV-21(c)
on the block of `C(R)`. -/
theorem diversityBase_enclosure_tendsto {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (effLo effHi x y : ℕ → V → ℝ) :
    let Gc := Condensation.cutGraph G
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    let meanLo : ℕ → Matrix V V ℝ := fun k =>
      Gc.bracketMatrixLower (γhi k) G.equalShares (x k) (y k)
    let meanHi : ℕ → Matrix V V ℝ := fun k => Gc.bracketMatrix (γlo k) G.equalShares (x k) (y k)
    -- the ends at every rule are those read on its component
    (∀ k R, effLo k R = Real.exp (logEndLower G (γlo k) (γhi k) (x k) (y k) R) ∧
      effHi k R = Real.exp (logEndUpper G (γlo k) (γhi k) (x k) (y k) R)) →
    -- the lower bracket is a subsolution
    (∀ k, Gc.IsSubsolution (γlo k) G.equalShares (x k)) →
    -- the upper bracket is a supersolution
    (∀ k, Gc.IsSupersolution (γhi k) G.equalShares (y k)) →
    -- the component solves tighten
    (∀ R, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) →
    -- the charges
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => γlo k R p) (fun k => γhi k R p) (G.diversityCharge R p)) ∧
    -- the solved charges
    (∀ R, BothEndsTendTo (fun k => x k R) (fun k => y k R) (G.diversityBase.solvedCharge R)) ∧
    -- the rows
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => Gc.bracketLower (γhi k) G.equalShares (x k) (y k) R p)
        (fun k => Gc.bracketUpper (γlo k) G.equalShares (x k) (y k) R p)
        (G.diversityBase.rows R p)) ∧
    -- the stay gains
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => stayGainEnd G (γhi k) (x k) R p)
        (fun k => stayGainEnd G (γlo k) (y k) R p)
        (G.stayGain G.diversityExportVector G.equalShares R p)) ∧
    -- the walk counts
    (∀ R,
      BothEndsTendTo (fun k => Condensation.walkCount G (y k) R)
        (fun k => Condensation.walkCount G (x k) R)
        (Condensation.walkCount G G.diversityBase.solvedCharge R)) ∧
    -- the mean matrix of every component
    (∀ R, ∀ S ∈ Condensation.component G R,
      BothEndsTendTo (fun k => meanLo k R S) (fun k => meanHi k R S)
        (G.diversityBase.mean R S)) ∧
    -- a certificate at every component from some step on
    (∀ᶠ k in atTop, ∀ R₀, ∃ z : V → ℝ, (∀ S ∈ Condensation.component G R₀, 0 < z S) ∧
      ∀ R ∈ Condensation.component G R₀,
        ∑ S ∈ Condensation.component G R₀, meanHi k R S * z S < z R) ∧
    -- the ends enclose the Diversity export vector from some step on
    (∀ᶠ k in atTop, ∀ R,
      effLo k R ≤ G.diversityExportVector R ∧ G.diversityExportVector R ≤ effHi k R) ∧
    -- the exports of every rule
    ∀ R, BothEndsTendTo (fun k => effLo k R) (fun k => effHi k R) (G.diversityExportVector R) := by
  exact DiversityEnclosure.diversityBase_enclosure_tendsto G hG effLo effHi x y

open DiversityIterationBrackets in
/-- **E-IV-21(d)′, tightening the Diversity export intervals by synchronous iteration** (IV.21(d)′;
IV.21(d)'s "Tightening solves exist, by synchronous iteration"). On a productive grammar there are
interval ends `effLo, effHi` and brackets `x, y` such that at step `k` the brackets are `k`
synchronous iterations of the cut operator at equal shares — from `0` at the lower interval charge
`γ̲_k = γ_{effHi k}`, and from the structural bound at the upper interval charge `γ̄_k = γ_{effLo
k}` — the ends are read bottom-up from the brackets by the sign-split Neumann formula (the equations
of `diversityBase_enclosure_tendsto`), the brackets are a subsolution at `γ̲_k` and a supersolution
at `γ̄_k`, and they tighten at every rule. With `diversityBase_enclosure_tendsto` the certified
exports are the output of an explicit iteration.

Reading: the charges `γlo`, `γhi` and the ends `logEndLower`, `logEndUpper` are those of
`diversityBase_enclosure_tendsto`; the brackets are iterates of
`Gc.chargedPhiAtShares (γ k) G.equalShares`, the structural bound `Gc.structuralBound`. -/
theorem diversity_iterationBrackets {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) :
    ∃ effLo effHi x y : ℕ → V → ℝ,
    let Gc := Condensation.cutGraph G
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    -- the lower bracket is `k` iterations from `0` at the step's own lower charge
    (∀ k, x k = (Gc.chargedPhiAtShares (γlo k) G.equalShares)^[k] 0) ∧
    -- the upper bracket is `k` iterations from the structural bound at the step's own upper charge
    (∀ k, y k = (Gc.chargedPhiAtShares (γhi k) G.equalShares)^[k]
      (Gc.structuralBound (γhi k) G.equalShares)) ∧
    -- the ends at every rule are those read on its component
    (∀ k R, effLo k R = Real.exp (logEndLower G (γlo k) (γhi k) (x k) (y k) R) ∧
      effHi k R = Real.exp (logEndUpper G (γlo k) (γhi k) (x k) (y k) R)) ∧
    -- the lower bracket is a subsolution
    (∀ k, Gc.IsSubsolution (γlo k) G.equalShares (x k)) ∧
    -- the upper bracket is a supersolution
    (∀ k, Gc.IsSupersolution (γhi k) G.equalShares (y k)) ∧
    -- the solves tighten
    (∀ R, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) := by
  exact DiversityIterationBrackets.diversity_iterationBrackets G hG

/-! ### Further statements: IV.24, IV.20′ -/

/-- **E-IV-24, all-exit rules as the rules of acyclic components** (IV.24, on Definition IV.D1).
*All-exit rules are exactly the rules of acyclic components.* A rule of an acyclic component is
all-exit, and conversely: a rule of a cyclic component references its component (if `|C| ≥ 2`, to
reach the other members; if `C = {R}` is cyclic, by definition).
Reading: "all-exit" is `Condensation.IsAllExit G R` (every production of `R` is an exit); "a rule of
an acyclic component" is `Condensation.IsAcyclicComponent G R` (`C(R) = {R}` and `R` does not
reference
itself). No hypothesis is read: the equivalence is structural and holds on every skeleton. -/
theorem isAllExit_iff_isAcyclicComponent {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (R : V) :
    Condensation.IsAllExit G R ↔ Condensation.IsAcyclicComponent G R := by
  exact Condensation.isAllExit_iff_isAcyclicComponent G R

/-- **E-IV-20′(e), a skeleton change confined below one rule** (IV.20 (e), masks at the Diversity
family). *A skeleton change confined below one rule.* A skeleton change confined to a sub-space
entered only through one rule `X` changes nothing outside it if it keeps `X`'s export (IV.18(a)):
the Diversity export vector, the solved charges, the charges and the base law of the new base agree
with those of `G` at every rule outside the sub-space.

Reading: the skeleton change is a mask `A` admitted as in E-IV-20(a): the new base is the base of
the preconditioned `G_A` (`(G.maskSub A).precondition s`), under the same gate (`hgate`).
Reading: "a sub-space entered only through `X`" is, as in E-IV-18(a), a set `D ∋ X` closed under
references (`hclosed`) which rules outside `D` enter only at `X` (`hentry`); "confined to it" is
`hconf`: the mask keeps every production of every rule outside `D`.
Reading: "keeps `X`'s export" is `hexp`, read at `X` whenever the start still reaches `X` in `G_A`
(if it does not, no rule outside `D` that the start reaches can reach `D`, and nothing is read).
Reading: "changes nothing outside it" is stated at every rule `T ∉ D` the start reaches in `G_A`
(the rules of the preconditioned `G_A` outside `D`), against `G`'s own base; a kept production `p`
of `T` is the production `⟨p, hp⟩` of `G_A`.
Reading: what a mask can do to the condensation, and to the charge of the new base, is in E-IV-20(b)
with its witness and in `diversityCharge_lt_maskSub_of_terminal`. -/
theorem diversityBase_maskSub_precondition_confined {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (s : V) (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (D : Finset V) (X : V) (hX : X ∈ D)
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = X)
    (hconf : ∀ T ∉ D, A T = Finset.univ)
    (hexp : ∀ hXr : X ∈ (G.maskSub A).reachSet s,
      ((G.maskSub A).precondition s).diversityExportVector ⟨X, hXr⟩ = G.diversityExportVector X) :
    ∀ (T : V) (hT : T ∈ (G.maskSub A).reachSet s), T ∉ D →
      ((G.maskSub A).precondition s).diversityExportVector ⟨T, hT⟩ = G.diversityExportVector T ∧
      ((G.maskSub A).precondition s).diversityBase.solvedCharge ⟨T, hT⟩ =
        G.diversityBase.solvedCharge T ∧
      (∀ (p : G.Production T) (hp : p ∈ A T),
        ((G.maskSub A).precondition s).diversityCharge ⟨T, hT⟩ ⟨p, hp⟩ =
          G.diversityCharge T p) ∧
      (∀ (p : G.Production T) (hp : p ∈ A T),
        ((G.maskSub A).precondition s).diversityBase.rows ⟨T, hT⟩ ⟨p, hp⟩ =
          G.diversityBase.rows T p) := by
  exact Skeleton.diversityBase_maskSub_precondition_confined G hG s A hgate
    D X hX hclosed hentry hconf hexp

/-! ### IV.13(f) — single rule: the exact condition, and its witnesses -/

open Classical in
/-- **E-IV-13(f, factor)** (IV.13 (f), the node accounting). Let `C(A) = {A}` be a single rule with
no cyclic component strictly below. At the
base every derivation `τ` from `A` has probability `Γ̄_D(A)/n_A` times, over the stays `s` applied
in its piece, the factors `(Γ̄_D(A)/n_A)^{k_s} e^{−g(s)}`, `k_s` the in-component multiplicity of
`s`: every node contributes `Γ̄_D(A)/n_A` at an exit and `(Γ̄_D(A)/n_A)^{k_s} e^{−g(s)}` at a stay
(the `k_s − 1` extra exits a stay opens are booked to it, the one remaining exit is the leading
factor).

Reading: the stays applied in the piece are the multiset `(G.piece τ).uses` filtered by
`Condensation.IsStay` (classically, as `G.stayCount` does), each counted once per application;
`g` is the stay gain at the base. Widened: no cyclicity hypothesis on `A` (an acyclic `A` has no
stay and the statement is IV.13(a)). -/
theorem diversityBase_prob_eq_mul_prod_stayFactor {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (A : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G A) (hC : Condensation.component G A = {A})
    (τ : G.Derivation A) :
    τ.prob G.diversityBase.rows =
      (G.diversityBase.solvedCharge A / G.n A) *
        (((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2).map fun q =>
          (G.diversityBase.solvedCharge q.1 / G.n q.1) ^ Condensation.stayMult G q.1 q.2 *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares q.1 q.2)).prod := by
  exact Skeleton.diversityBase_prob_eq_mul_prod_stayFactor G hG A hbelow hC τ

/-- **E-IV-13(f)** (IV.13 (f), the exact condition). Let `C(A) = {A}` be a single rule with no
cyclic component strictly below. At the
base, all derivations from `A` with `j` stays are equiprobable, for every `j`, exactly when every
stay `s` of `A` contributes the same factor `(Γ̄_D(A)/n_A)^{k_s} e^{−g(s)}`, `k_s` its
in-component multiplicity. Both directions. IV.13(b)'s one-stay hypothesis is one sufficient
case.

Reading: "equiprobable for every `j`" is: for every `j` and every two derivations from `A` with
stay count `j`, their base probabilities agree; "every stay contributes the same factor" is: any
two stays of `A` have equal factors; `g` is the stay gain at the base. Widened: no cyclicity
hypothesis on `A` (with no stay both sides hold, the left by IV.13(a)). -/
theorem diversityBase_levelFair_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (A : V)
    (hbelow : Condensation.IsAcyclicStrictlyBelow G A) (hC : Condensation.component G A = {A}) :
    (∀ (j : ℕ) (τ τ' : G.Derivation A), G.stayCount τ = j → G.stayCount τ' = j →
        τ.prob G.diversityBase.rows = τ'.prob G.diversityBase.rows) ↔
      ∀ s s' : G.Production A, Condensation.IsStay G A s → Condensation.IsStay G A s' →
        (G.diversityBase.solvedCharge A / G.n A) ^ Condensation.stayMult G A s *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares A s) =
          (G.diversityBase.solvedCharge A / G.n A) ^ Condensation.stayMult G A s' *
            Real.exp (-G.stayGain G.diversityExportVector G.equalShares A s') := by
  exact Skeleton.diversityBase_levelFair_iff G hG A hbelow hC

/-- WITNESS grammar W-IV.13 of IV.13(f): `A → ⟨A⟩ | ⟨A⟩ | a` — one rule `0`; productions `0` and
`1` are the two identical stays `⟨A⟩`, production `2` is the exit `a`. -/
abbrev identicalStays : Skeleton (Fin 1) where
  Production := fun _ => Fin 3
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p.val < 2 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13′, witness W-IV.13: two identical stays keep level fairness** (IV.13′; WITNESS for
IV.13(f)). On `A → ⟨A⟩ | ⟨A⟩ | a` (a single cyclic rule, nothing below): `Γ̄_D(A) = √3`; for every
`j` there are `2^j` derivations from `A` with `j` stays, and they all have one base probability.

Reading: "`2^j` derivations with `j` stays" is the cardinality of the subtype of derivations from
`A` with stay count `j`; "one probability" is pairwise equality of their base probabilities. -/
theorem witness_identicalStays_levelFair :
    Condensation.component identicalStays 0 = {0} ∧ ¬ Condensation.IsAcyclicComponent
        identicalStays 0
        ∧
    Condensation.IsAcyclicStrictlyBelow identicalStays 0 ∧
    identicalStays.diversityBase.solvedCharge 0 = Real.sqrt 3 ∧
    ∀ j : ℕ,
      Nat.card {τ : identicalStays.Derivation 0 // identicalStays.stayCount τ = j} = 2 ^ j ∧
      ∀ τ τ' : identicalStays.Derivation 0,
        identicalStays.stayCount τ = j → identicalStays.stayCount τ' = j →
          τ.prob identicalStays.diversityBase.rows =
            τ'.prob identicalStays.diversityBase.rows := by
  exact ⟨Condensation.component_eq_singleton_of_fin_one _ 0,
      Skeleton.IdenticalStaysWitness.identicalStays_not_isAcyclicComponent,
      Condensation.isAcyclicStrictlyBelow_of_fin_one _ 0,
      Skeleton.IdenticalStaysWitness.identicalStays_solvedCharge, fun j =>
      ⟨Skeleton.IdenticalStaysWitness.natCard_stayCount_eq j,
      Skeleton.IdenticalStaysWitness.identicalStays_levelFair j⟩⟩

/-- WITNESS grammar W-IV.13′ of IV.13(f):
`A → ⟨A⟩⟨T⟩ | ⟨A⟩⟨T⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨U⟩`, `T → t₁ | … | t₁₀`, `U → u₁ | u₂` —
rule `0` is `A` (productions `0`, `1` the mixed stays `⟨A⟩⟨T⟩`, productions `2`, `3`, `4` the
branching stays `⟨A⟩⟨A⟩`, production `5` the exit `⟨U⟩`), rule `1` is `T` (ten terminal
productions), rule `2` is `U` (two terminal productions). -/
abbrev twoKindStayGrammar : Skeleton (Fin 3) where
  Production := fun R => Fin (if R = 0 then 6 else if R = 1 then 10 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 then
      (if p.val < 2 then (if S = 0 ∨ S = 1 then 1 else 0)
        else if p.val < 5 then (if S = 0 then 2 else 0)
        else (if S = 2 then 1 else 0))
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13″, witness W-IV.13′: different stays with coinciding factors keep level fairness**
(IV.13″; WITNESS for IV.13(f) that two stays of different kinds whose factors coincide keep level
fairness). On `A → ⟨A⟩⟨T⟩ | ⟨A⟩⟨T⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨U⟩`, `T → t₁ | … | t₁₀`,
`U → u₁ | u₂` (a single rule, acyclic below): `γ_D = 1/10` on the mixed stays, `1` on the branching
stays, `1/2` on the exit; `Γ̄_D(A) = 3/2`; the base row of `A` is
`(5/32, 5/32, 1/16, 1/16, 1/16, 1/2)`; both kinds of stay contribute the factor
`(Γ̄_D(A)/n_A)^{k_s} e^{−g(s)} = 1/64`; every derivation from `A` with `j` stays has base
probability `(1/4)(1/64)^j`.

Reading: productions are named by index as in `twoKindStayGrammar`; "both kinds of stay contribute
`1/64`" is stated for every stay of `A`; `g` is the stay gain at the base. -/
theorem witness_twoKindStayGrammar_stayCount_prob_eq :
    Condensation.component twoKindStayGrammar 0 = {0} ∧
    Condensation.IsAcyclicStrictlyBelow twoKindStayGrammar 0 ∧
    (∀ p : twoKindStayGrammar.Production 0, twoKindStayGrammar.diversityCharge 0 p =
      if p.val < 2 then 1 / 10 else if p.val < 5 then 1 else 1 / 2) ∧
    twoKindStayGrammar.diversityBase.solvedCharge 0 = 3 / 2 ∧
    (∀ p : twoKindStayGrammar.Production 0, twoKindStayGrammar.diversityBase.rows 0 p =
      if p.val < 2 then 5 / 32 else if p.val < 5 then 1 / 16 else 1 / 2) ∧
    (∀ p : twoKindStayGrammar.Production 0, Condensation.IsStay twoKindStayGrammar 0 p →
      (twoKindStayGrammar.diversityBase.solvedCharge 0 / twoKindStayGrammar.n 0) ^
          Condensation.stayMult twoKindStayGrammar 0 p *
        Real.exp (-twoKindStayGrammar.stayGain twoKindStayGrammar.diversityExportVector
          twoKindStayGrammar.equalShares 0 p) = 1 / 64) ∧
    ∀ (j : ℕ) (τ : twoKindStayGrammar.Derivation 0), twoKindStayGrammar.stayCount τ = j →
      τ.prob twoKindStayGrammar.diversityBase.rows = 1 / 4 * (1 / 64) ^ j := by
  exact ⟨TwoKindStayWitness.component_eq 0, TwoKindStayWitness.isAcyclicStrictlyBelow,
      TwoKindStayWitness.diversityCharge_zero, TwoKindStayWitness.solvedCharge_zero,
      TwoKindStayWitness.rows_zero, TwoKindStayWitness.stayFactor_zero, TwoKindStayWitness.prob_eq⟩

/-- WITNESS grammar of IV.13(f) (the condition can fail): `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` — one rule `0`;
production `0` is the stay `⟨A⟩`, production `1` the stay `⟨A⟩⟨A⟩`, production `2` the exit `a`. -/
abbrev unfairStays : Skeleton (Fin 1) where
  Production := fun _ => Fin 3
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p.val = 0 then 1 else if p.val = 1 then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **E-IV-13‴, witness: level fairness fails when stay factors differ** (IV.13‴; WITNESS that the
condition of IV.13(f) can fail). On `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` (a single cyclic rule, nothing below) the
base is not level fair: the two derivations with one stay, `A → ⟨A⟩, A → a` and
`A → ⟨A⟩⟨A⟩, A → a, A → a`, have different base probabilities, the first standing to the second in
the ratio `3(1 + 2Γ̄_D(A))/(Γ̄_D(A)(1 + Γ̄_D(A))) = 2.56…`, where `Γ̄_D(A)` is the positive root of
`2Γ̄³ − 6Γ̄ − 3 = 0` (from `3/Γ̄ = 1/(1 + Γ̄) + 1/(1 + 2Γ̄) + 1`; `Γ̄_D(A) ≈ 1.9422`).

Reading: the two derivations are named by their applications; "`2.56…`" is the interval
`[2.56, 2.57)` (a truncation); the cubic is the fixed-point equation cleared of denominators; with
it the ratio is given exactly. The value `1.9422` is not stated. -/
theorem witness_unfairStays_stayCount_eq_one_prob_ne :
    Condensation.component unfairStays 0 = {0} ∧
    ¬ Condensation.IsAcyclicComponent unfairStays 0 ∧
    Condensation.IsAcyclicStrictlyBelow unfairStays 0 ∧
    2 * unfairStays.diversityBase.solvedCharge 0 ^ 3 -
        6 * unfairStays.diversityBase.solvedCharge 0 - 3 = 0 ∧
    ∃ τ₁ τ₂ : unfairStays.Derivation 0,
      τ₁.uses = {⟨0, 0⟩, ⟨0, 2⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩} ∧
      unfairStays.stayCount τ₁ = 1 ∧ unfairStays.stayCount τ₂ = 1 ∧
      τ₁.prob unfairStays.diversityBase.rows ≠
        τ₂.prob unfairStays.diversityBase.rows ∧
      τ₁.prob unfairStays.diversityBase.rows /
          τ₂.prob unfairStays.diversityBase.rows =
        3 * (1 + 2 * unfairStays.diversityBase.solvedCharge 0) /
          (unfairStays.diversityBase.solvedCharge 0 *
            (1 + unfairStays.diversityBase.solvedCharge 0)) ∧
      2.56 ≤ τ₁.prob unfairStays.diversityBase.rows /
          τ₂.prob unfairStays.diversityBase.rows ∧
      τ₁.prob unfairStays.diversityBase.rows /
          τ₂.prob unfairStays.diversityBase.rows < 2.57 := by
  exact ⟨Condensation.component_eq_singleton_of_fin_one _ 0,
      Skeleton.UnfairStaysWitness.unfairStays_not_isAcyclicComponent,
      Condensation.isAcyclicStrictlyBelow_of_fin_one _ 0,
      Skeleton.UnfairStaysWitness.unfairStays_cubic,
      Skeleton.UnfairStaysWitness.unfairStays_exists_stayCount_eq_one_prob_ratio⟩

end PricedGrammars.Book.ChapterIV
