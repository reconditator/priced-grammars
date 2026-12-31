/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Analysis.ENNRealProductBounds
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LocalSurvival

/-!
# Local extinction at a rule without irreducibility: Park and finite certificates on its class

For a strictly positive law `Q` on a productive countable skeleton, with no irreducibility, the
local extinction probability at `{o}` read from `o` itself is decided by the local rate at `o`:
`q(o, {o}) = 1` iff `ρ_loc(o) ≤ 1`, iff a Park certificate exists on the class `C(o)` of `o` (a
`y`, positive and finite on `C(o)`, with `M_Q|_{C(o)} • y ≤ y`), and `q(o, {o}) < 1` iff some
finite truncation of the mean matrix has convergence norm above one at `o`. At `ρ_loc(o) ≤ 1`,
`q(R, {o}) = 1` from every rule reachable from `o` and from every rule that does not reach `o`; at
`ρ_loc(o) > 1`, `q(R, {o}) < 1` from every rule that reaches `o`.

## Main results

* `CountableSkeleton.localExtinctionProb_singleton_self_eq_one_of_localRate_le_one` — `G`
  productive, `Q` strictly positive, `ρ_loc(o) ≤ 1`: `q(o, {o}) = 1`.
* `CountableSkeleton.localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one`,
  `CountableSkeleton.localExtinctionProb_singleton_eq_one_of_not_reach` — the same hypotheses:
  `q(R, {o}) = 1` at every rule reachable from `o`; for any law, at every rule not reaching `o`.
* `CountableSkeleton.localRate_le_one_iff_exists_restrict_smul_le` — `Q` strictly positive:
  `ρ_loc(o) ≤ 1` iff a Park certificate exists on `C(o)`.
* `CountableSkeleton.localExtinctionProb_singleton_eq_one_of_restrict_smul_le` — `G` productive,
  `Q` strictly positive, a Park certificate on `C(o)`: `q(R, {o}) = 1` at every rule reachable
  from `o`.
* `CountableSkeleton.localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach` — `G`
  productive, `Q` strictly positive, `ρ_loc(o) > 1`: `q(R, {o}) < 1` at every rule reaching `o`;
  `CountableSkeleton.hasLocalSurvival_of_one_lt_localRate` — local survival at `o`.
* `CountableSkeleton.localExtinctionProb_singleton_self_eq_one_iff`,
  `CountableSkeleton.localExtinctionProb_singleton_self_eq_one_iff_exists_restrict_smul_le`,
  `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_exists_finset` — `G`
  productive, `Q` strictly positive: local extinction at `o` from `o` iff `ρ_loc(o) ≤ 1` iff a
  Park certificate on `C(o)`; local survival at `o` from `o` iff a finite truncation of `M_Q` has
  convergence norm above one at `o`.

## Modeling decisions

* **The renewal bound at a single rule.** `w = 1 − q(·, {o})` satisfies, with a gap `g ≥ 0` of the
  union bound, `w + g ≤ w(o) · M_Q(·, o) + M_{taboo o} • w`. Without irreducibility, `q(·, {o}) < 1`
  exactly at the rules that reach `o` (if `q(o, {o}) < 1`), the strict union bound counts only
  references to those rules
  (`CountableSkeleton.one_lt_generatingMap_add_meanMatrix_smul_of_filter`), and the linear
  supersolution is the indicator of those rules on the set of rules met from `o` by paths that avoid
  `o` in between. The irreducible case
  (`CountableSkeleton.localExtinctionProb_singleton_eq_one_of_localRate_le_one`) is read off this
  one.
* **The finite witness in the class.** Above local rate one the finite set of rules is cut to the
  class of `o` (`CountableSkeleton.truncation_pow_apply_le_filter_component`), so every rule of it
  reaches `o` and is reached from `o`.
* `C(o)` is `CountableSkeleton.component o`; `M_Q|_{C(o)}` is `NonnegKernel.restrict`.

## Scope

* Productivity cannot be dropped: a single rule `o` whose only production is `o → o` has the
  certificate `y = 1` and `q(o, {o}) = 0`
  (`CountableSkeleton.LocalExtinctionCertificateWitness.loop_certificate_not_productive`).
* At `ρ_loc(o) ≤ 1` local extinction is not claimed from a rule that reaches `o` without being
  reached from it: a chain outside the class feeding `o` at every generation survives with positive
  probability at local rate zero
  (`CountableSkeleton.LocalSurvivalByClassWitness.hasLocalSurvival_not_iff_class`). For the same
  reason local survival at `o` from some rule (`HasLocalSurvival`) does not imply `ρ_loc(o) > 1`
  without irreducibility.

## Tags

countable skeleton, local extinction, local survival, Park certificate, communicating class,
local rate, renewal
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A rule that does not reach `o` avoids it**: for a law, `a_{{o}}(R) = 1` at every rule `R`
from which `o` is not reachable. -/
theorem avoidanceVector_eq_one_of_not_reach (Q : G.ProperLaw) {R o : V} (h : ¬ G.Reach R o) :
    G.avoidanceVector Q.rows {o} R = 1 := by
  have key : ∀ n, ∀ S, ¬ G.Reach S o → (G.avoidanceMap Q.rows {o})^[n] 1 S = 1 := by
    intro n
    induction n with
    | zero => intro S _; rfl
    | succ n ih =>
      intro S hS
      have hSo : S ∉ ({o} : Set V) := fun h' => hS (by
        rw [Set.mem_singleton_iff] at h'
        rw [h']
        exact Relation.ReflTransGen.refl)
      rw [Function.iterate_succ_apply', avoidanceMap_apply, if_neg hSo, generatingMap_apply]
      calc ∑' p, Q.rows S p * (G.mult S p).prod
            (fun U k => (G.avoidanceMap Q.rows {o})^[n] 1 U ^ k)
          = ∑' p, Q.rows S p := tsum_congr fun p => by
            rw [Finsupp.prod, Finset.prod_eq_one fun U hU => ?_, mul_one]
            rw [ih U fun hU' => hS (Relation.ReflTransGen.head
              ⟨p, Finsupp.mem_support_iff.1 hU⟩ hU'), one_pow]
        _ = 1 := Q.tsum_rows S
  have ha : G.avoidanceVector Q.rows {o} R = ⨅ n, (G.avoidanceMap Q.rows {o})^[n] 1 R := by
    rw [avoidanceVector, iInf_apply]
  rw [ha]
  exact le_antisymm (iInf_le_of_le 0 le_rfl) (le_iInf fun n => (key n R h).ge)

/-- **The strict union bound at a production, counting only the references below one**: for
`x ≤ 1`, if a production references, with multiplicity, at least two rules where `x < 1`, then
`1 < Π_S x(S)^{c_p(S)} + Σ_S c_p(S)(1 − x(S))`. -/
theorem one_lt_prod_mult_add_tsum_of_filter {x : V → ℝ≥0∞} (hx : x ≤ 1) {R : V}
    (p : G.Production R) (hdeg : 2 ≤ ((G.mult R p).filter fun U => x U < 1).degree) :
    1 < (G.mult R p).prod (fun U k => x U ^ k) +
      ∑' U, (G.mult R p U : ℝ≥0∞) * (1 - x U) := by
  classical
  set b := G.mult R p
  have hone : ∀ U, ¬ x U < 1 → x U = 1 := fun U h => le_antisymm (hx U) (not_lt.1 h)
  have hprod : b.prod (fun U k => x U ^ k) = (b.filter fun U => x U < 1).prod
      (fun U k => x U ^ k) := by
    rw [← Finsupp.prod_filter_mul_prod_filter_not (fun U => x U < 1) b]
    have h1 : (b.filter fun a => ¬ x a < 1).prod (fun U k => x U ^ k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun U hU => ?_
      rw [Finsupp.support_filter, Finset.mem_filter] at hU
      rw [hone U hU.2, one_pow]
    rw [h1, mul_one]
  have hsum : ∑' U, (b U : ℝ≥0∞) * (1 - x U) =
      ∑' U, ((b.filter fun U => x U < 1) U : ℝ≥0∞) * (1 - x U) := tsum_congr fun U => by
    by_cases hU : x U < 1
    · rw [Finsupp.filter_apply_pos (fun U => x U < 1) b hU]
    · rw [Finsupp.filter_apply_neg (fun U => x U < 1) b hU, hone U hU, tsub_self]
      simp
  rw [hprod, hsum]
  refine Finsupp.one_lt_prod_pow_add_tsum _ hx hdeg fun U hU => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hU
  exact hU.2

/-- **The strict union bound at a node, counting only the references below one**: for a strictly
positive law and `x ≤ 1`, if a production of `R` references, with multiplicity, at least two rules
where `x < 1`, then `1 < T_Q(x)(R) + (M_Q • (1 − x))(R)`. -/
theorem one_lt_generatingMap_add_meanMatrix_smul_of_filter {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {x : V → ℝ≥0∞} (hx : x ≤ 1) {R : V} (p : G.Production R)
    (hdeg : 2 ≤ ((G.mult R p).filter fun U => x U < 1).degree) :
    1 < G.generatingMap Q.rows x R + (G.meanMatrix Q.rows • fun S => 1 - x S) R := by
  rw [generatingMap_apply, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  have hQtop : Q.rows R p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)
  have hfin : ∑' p, Q.rows R p * 1 ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    exact ENNReal.one_ne_top
  calc (1 : ℝ≥0∞) = ∑' p, Q.rows R p * 1 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    _ < _ := ENNReal.tsum_lt_tsum (i := p) hfin
        (fun p => by
          rw [← mul_add, ← tsum_mult_mul_eq_sum]
          exact mul_le_mul' le_rfl (Finsupp.one_le_prod_pow_add_tsum _ hx))
        (by
          rw [← mul_add, ← tsum_mult_mul_eq_sum]
          have h := ENNReal.mul_lt_mul_left (hQ R p).ne' hQtop
            (one_lt_prod_mult_add_tsum_of_filter hx p hdeg)
          simpa [mul_comm] using h)

/-- **The slack of the renewal bound has no potential at local rate at most one**: for a law
with `ρ_loc(o) ≤ 1`, let `w = 1 - q(·, {o})`, `M` the mean matrix and `L` its taboo kernel at `o`.
The slack `M • w - w` has potential zero at `o` under `L`, and `w(o)` is at most `w(o)` times the
potential at `o` of the mass of references to `o`. -/
private theorem potential_taboo_slack_eq_zero (Q : G.ProperLaw) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) :
    ((G.meanMatrix Q.rows).taboo {o}).potential (fun S =>
        (G.meanMatrix Q.rows • fun U => 1 - G.localExtinctionProb Q.rows {o} U) S -
          (1 - G.localExtinctionProb Q.rows {o} S)) o = 0 ∧
      1 - G.localExtinctionProb Q.rows {o} o ≤ (1 - G.localExtinctionProb Q.rows {o} o) *
        ((G.meanMatrix Q.rows).taboo {o}).potential
          (G.meanMatrix Q.rows • ({o} : Set V).indicator 1) o := by
  classical
  set K := G.meanMatrix Q.rows with hK
  set L := K.taboo {o} with hL
  set m0 : V → ℝ≥0∞ := K • ({o} : Set V).indicator 1 with hm0
  set E := L.potential m0 with hEdef
  set ℓ := G.localExtinctionProb Q.rows {o} with hℓdef
  have hℓ1 : ℓ ≤ 1 := fun S => localExtinctionProb_le_one Q {o} S
  have hfix : G.generatingMap Q.rows ℓ = ℓ := generatingMap_localExtinctionProb Q {o}
  have hEo : E o ≤ 1 := potential_taboo_singleton_le_one Q.rows hloc
  set w : V → ℝ≥0∞ := fun S => 1 - ℓ S with hwdef
  have hwtop : w o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hbon : ∀ S, w S ≤ (K • w) S := fun S => by
    have h := one_le_generatingMap_add_meanMatrix_smul Q hℓ1 S
    rw [hfix] at h
    exact tsub_le_iff_left.2 h
  set g : V → ℝ≥0∞ := fun S => (K • w) S - w S with hgdef
  have hsub : w + g ≤ (fun S => w o * m0 S) + L • w := fun S => by
    simp only [Pi.add_apply, hgdef]
    rw [add_tsub_cancel_of_le (hbon S), NonnegKernel.smul_apply_eq_mul_add_taboo_smul K o w S]
  have hwE : ∀ S, S ≠ o → w S ≤ E S := fun S hS =>
    (tsub_le_tsub_left (avoidanceVector_le_localExtinctionProb Q.rows {o} S) 1).trans
      (one_sub_avoidanceVector_le_potential Q o hS)
  have hLw : L • w ≤ L • E := fun S => by
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    refine ENNReal.tsum_le_tsum fun U => ?_
    by_cases hU : U = o
    · subst hU
      simp [hL, NonnegKernel.taboo_apply_of_mem K (Set.mem_singleton U)]
    · exact mul_le_mul' le_rfl (hwE U hU)
  have hLE : L • E ≤ E := by
    conv_rhs => rw [hEdef, NonnegKernel.potential_eq]
    exact le_add_self
  have htail := NonnegKernel.tendsto_pow_smul_potential_zero L m0 (i := o)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hEo)
  have htend : Tendsto (fun n => (L ^ n • w) o) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
      (fun n => zero_le) (fun n => ?_)
    rw [(NonnegKernel.pow_succ_smul L n w).1]
    exact (NonnegKernel.smul_mono_right _ (hLw.trans hLE)) o
  have hmain := NonnegKernel.add_potential_le_of_add_le L hsub htend
  have hpot : L.potential (fun S => w o * m0 S) o = w o * E o := by
    rw [NonnegKernel.potential_apply, hEdef, NonnegKernel.potential_apply,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => NonnegKernel.pow_smul_const_mul_apply L k _ m0 o
  rw [hpot] at hmain
  have hwle : w o + L.potential g o ≤ w o + 0 := by
    rw [add_zero]
    exact hmain.trans (mul_le_of_le_one_right' hEo)
  have hP0 : L.potential g o = 0 :=
    nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hwtop).1 hwle)
  exact ⟨hP0, le_self_add.trans hmain⟩

open Classical in
/-- **The taboo potential of the references into a set closed under predecessors**: for a law
and a set `A` of rules that contains `o` and every rule referencing, with positive mean, a rule of
`A`, suppose that each production of each rule met from `o` under the taboo kernel `L` at `o`
references, with multiplicity, at most one rule of `A`. Then the potential at `o` under `L` of the
mass of references to `o`, plus the mass at each rule of `A` of the productions with no reference
into `A`, is at most one. -/
private theorem potential_taboo_add_le_one_of_degree_le_one (Q : G.ProperLaw) {o : V}
    {A : V → Prop} [DecidablePred A] (hAo : A o)
    (hA : ∀ S U, G.meanMatrix Q.rows S U ≠ 0 → A U → A S)
    (hlin : ∀ S, (∃ m, ((G.meanMatrix Q.rows).taboo {o} ^ m) o S ≠ 0) →
      ∀ p : G.Production S, ((G.mult S p).filter A).degree ≤ 1) :
    ((G.meanMatrix Q.rows).taboo {o}).potential
      (G.meanMatrix Q.rows • ({o} : Set V).indicator 1 + fun S => if A S then
        ∑' p, (if (G.mult S p).filter A = 0 then Q.rows S p else 0) else 0) o ≤ 1 := by
  set K := G.meanMatrix Q.rows with hK
  set L := K.taboo {o} with hL
  set m0 : V → ℝ≥0∞ := K • ({o} : Set V).indicator 1 with hm0
  set ind : V → ℝ≥0∞ := fun U => if A U then 1 else 0 with hind
  set e : V → ℝ≥0∞ := fun S => if A S then
    ∑' p, (if (G.mult S p).filter A = 0 then Q.rows S p else 0) else 0 with hedef
  have hdegsum : ∀ {S : V} (p : G.Production S),
      ∑ U ∈ (G.mult S p).support, (G.mult S p U : ℝ≥0∞) * ind U =
        (((G.mult S p).filter A).degree : ℝ≥0∞) := fun {S} p => by
    rw [Finsupp.degree_apply, Finsupp.support_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h : A U
    · simp [hind, h, Finsupp.filter_apply_pos A _ h]
    · simp [hind, h]
  have hrow : ∀ S, A S → (∃ m, (L ^ m) o S ≠ 0) → (K • ind) S + e S ≤ 1 := by
    intro S hS hZ
    rw [hK, meanMatrix_smul_apply, hedef]
    simp only [if_pos hS]
    rw [← ENNReal.tsum_add]
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans (Q.tsum_rows S).le
    rw [hdegsum p]
    by_cases h0 : (G.mult S p).filter A = 0
    · simp [h0]
    · have h1 : ((G.mult S p).filter A).degree = 1 := by
        have := hlin S hZ p
        have : ((G.mult S p).filter A).degree ≠ 0 :=
          fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      simp [h0, h1]
  set y : V → ℝ≥0∞ := fun S => if ∃ m, (L ^ m) o S ≠ 0 then ind S else ⊤ with hydef
  have hsup : m0 + e + L • y ≤ y := fun S => by
    by_cases hZ : ∃ m, (L ^ m) o S ≠ 0
    · have hLy : (L • y) S = (L • ind) S := by
        rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
        refine tsum_congr fun U => ?_
        by_cases hLSU : L S U = 0
        · simp [hLSU]
        · have hZU : ∃ m, (L ^ m) o U ≠ 0 := by
            obtain ⟨m, hm⟩ := hZ
            refine ⟨m + 1, ?_⟩
            rw [pow_succ, NonnegKernel.mul_apply]
            exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hm hLSU))
              (ENNReal.le_tsum (f := fun T => (L ^ m) o T * L T U) S))
          simp [hydef, hZU]
      have hsplit := NonnegKernel.smul_apply_eq_mul_add_taboo_smul K o ind S
      rw [show ind o = 1 from if_pos hAo, one_mul] at hsplit
      simp only [Pi.add_apply, hydef, if_pos hZ]
      rw [hLy]
      by_cases hS : A S
      · calc m0 S + e S + (L • ind) S = (K • ind) S + e S := by rw [hsplit]; ring
          _ ≤ 1 := hrow S hS hZ
          _ = ind S := (if_pos hS).symm
      · have hK0 : (K • ind) S = 0 := by
          rw [NonnegKernel.smul_apply]
          refine ENNReal.tsum_eq_zero.2 fun U => ?_
          by_cases hU : A U
          · have hKSU : K S U = 0 := by
              by_contra hKSU
              exact hS (hA S U hKSU hU)
            simp [hKSU]
          · simp [hind, hU]
        have heS : e S = 0 := by simp [hedef, hS]
        rw [heS, add_zero, ← hsplit, hK0]
        exact zero_le
    · simp [hydef, hZ]
  refine ((NonnegKernel.potential_le_of_le L hsup) o).trans ?_
  have ho : ∃ m, (L ^ m) o o ≠ 0 := ⟨0, by
    rw [pow_zero, NonnegKernel.one_apply_self]
    exact one_ne_zero⟩
  simp [hydef, ho, hind, hAo]

/-- **Local extinction at `o` from `o` at local rate at most one, with no irreducibility**: on a
productive skeleton, for a strictly positive law with `ρ_loc(o) ≤ 1`, `q(o, {o}) = 1`. By the
renewal bound at `o` with the gap of the union bound counted on the rules that reach `o`. -/
theorem localExtinctionProb_singleton_self_eq_one_of_localRate_le_one (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} (hloc : G.localRate Q.rows o ≤ 1) :
    G.localExtinctionProb Q.rows {o} o = 1 := by
  classical
  set K := G.meanMatrix Q.rows with hK
  set L := K.taboo {o} with hL
  set m0 : V → ℝ≥0∞ := K • ({o} : Set V).indicator 1 with hm0
  set E := L.potential m0 with hEdef
  set ℓ := G.localExtinctionProb Q.rows {o} with hℓdef
  have hℓ1 : ℓ ≤ 1 := fun S => localExtinctionProb_le_one Q {o} S
  have hfix : G.generatingMap Q.rows ℓ = ℓ := generatingMap_localExtinctionProb Q {o}
  have hEo : E o ≤ 1 := potential_taboo_singleton_le_one Q.rows hloc
  by_contra hne
  have hlto : ℓ o < 1 := lt_of_le_of_ne (hℓ1 o) hne
  -- `ℓ < 1` exactly at the rules that reach `o`
  have hltR : ∀ S, G.Reach S o → ℓ S < 1 := fun S hS => lt_of_le_of_ne (hℓ1 S) fun h =>
    hne (eq_one_of_reach_of_generatingMap_eq hQ hℓ1 hfix hS h)
  have hreachR : ∀ S, ℓ S < 1 → G.Reach S o := fun S hS => by
    by_contra h
    have h1 := avoidanceVector_le_localExtinctionProb Q.rows {o} S
    rw [avoidanceVector_eq_one_of_not_reach Q h] at h1
    exact absurd (h1.trans_lt hS) (lt_irrefl 1)
  set w : V → ℝ≥0∞ := fun S => 1 - ℓ S with hwdef
  have hw0 : w o ≠ 0 := (tsub_pos_of_lt hlto).ne'
  have hwtop : w o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  set g : V → ℝ≥0∞ := fun S => (K • w) S - w S with hgdef
  obtain ⟨hP0, hmain⟩ : L.potential g o = 0 ∧ w o ≤ w o * E o :=
    potential_taboo_slack_eq_zero Q hloc
  -- the rules met from `o` by paths avoiding `o`
  have hclos : ∀ {S T : V} (p : G.Production S), (∃ m, (L ^ m) o S ≠ 0) →
      G.mult S p T ≠ 0 → ∃ m, (L ^ m) o T ≠ 0 := by
    rintro S T p ⟨m, hm⟩ hp
    by_cases hT : T = o
    · refine ⟨0, ?_⟩
      rw [hT, pow_zero, NonnegKernel.one_apply_self]
      exact one_ne_zero
    · refine ⟨m + 1, ?_⟩
      have hLST : L S T ≠ 0 := by
        rw [hL, NonnegKernel.taboo_apply_of_notMem K (show T ∉ ({o} : Set V) from hT)]
        exact (meanMatrix_ne_zero_iff_refs hQ S T).2 ⟨p, hp⟩
      rw [pow_succ, NonnegKernel.mul_apply]
      exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hm hLST))
        (ENNReal.le_tsum (f := fun U => (L ^ m) o U * L U T) S))
  have hg0 : ∀ S, (∃ m, (L ^ m) o S ≠ 0) → g S = 0 := fun S ⟨m, hm⟩ => by
    have h1 : (L ^ m) o S * g S ≤ L.potential g o := by
      rw [NonnegKernel.potential_apply]
      refine le_trans ?_ (ENNReal.le_tsum m)
      rw [NonnegKernel.smul_apply]
      exact ENNReal.le_tsum (f := fun U => (L ^ m) o U * g U) S
    rw [hP0, nonpos_iff_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hm
  have hlin : ∀ S, (∃ m, (L ^ m) o S ≠ 0) → ∀ p : G.Production S,
      ((G.mult S p).filter fun U => ℓ U < 1).degree ≤ 1 := fun S hS p => by
    by_contra hdeg
    have h := one_lt_generatingMap_add_meanMatrix_smul_of_filter hQ hℓ1 p (by omega)
    rw [hfix] at h
    have hgS : w S < (K • w) S := ENNReal.sub_lt_of_lt_add (hℓ1 S) (by rwa [add_comm])
    exact (tsub_pos_of_lt hgS).ne' (hg0 S hS)
  -- the mass of the productions with no reference to a rule reaching `o`
  set e : V → ℝ≥0∞ := fun S => if ℓ S < 1 then
    ∑' p, (if (G.mult S p).filter (fun U => ℓ U < 1) = 0 then Q.rows S p else 0) else 0 with hedef
  have hpotle : L.potential (m0 + e) o ≤ 1 :=
    potential_taboo_add_le_one_of_degree_le_one Q (A := fun U => ℓ U < 1) hlto
      (fun S U hKSU hU => by
        obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q.rows S U).1 hKSU
        exact hltR S (Relation.ReflTransGen.head ⟨p, hp⟩ (hreachR U hU)))
      hlin
  rw [NonnegKernel.potential_add] at hpotle
  -- productivity: a rule met from `o` and reaching `o` has a production avoiding that set
  have hexist : ∀ R, G.IsProductive R → (∃ m, (L ^ m) o R ≠ 0) → ℓ R < 1 →
      ∃ S, (∃ m, (L ^ m) o S ≠ 0) ∧ ℓ S < 1 ∧
        ∃ p : G.Production S, (G.mult S p).filter (fun U => ℓ U < 1) = 0 := by
    intro R hR
    induction hR with
    | @step T p _ ih =>
      intro hZ hT
      by_cases h0 : (G.mult T p).filter (fun U => ℓ U < 1) = 0
      · exact ⟨T, hZ, hT, p, h0⟩
      · obtain ⟨U, hU⟩ := Finsupp.support_nonempty_iff.2 h0
        rw [Finsupp.support_filter, Finset.mem_filter] at hU
        exact ih U (Finsupp.mem_support_iff.1 hU.1) (hclos p hZ (Finsupp.mem_support_iff.1 hU.1))
          hU.2
  obtain ⟨S, ⟨m, hm⟩, hS, p, hp⟩ := hexist o (hG o) ⟨0, by
    rw [pow_zero, NonnegKernel.one_apply_self]
    exact one_ne_zero⟩ hlto
  have heS : e S ≠ 0 := by
    refine (lt_of_lt_of_le (hQ S p) ?_).ne'
    simp only [hedef, if_pos hS]
    refine le_trans ?_ (ENNReal.le_tsum p)
    simp [hp]
  have hepos : L.potential e o ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hm heS)) ?_)
    rw [NonnegKernel.potential_apply]
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum (f := fun U => (L ^ m) o U * e U) S
  have hElt : E o < 1 := lt_of_lt_of_le
    (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hEo) hepos) hpotle
  have hfinal : w o * E o < w o := by
    have h := ENNReal.mul_lt_mul_left hw0 hwtop hElt
    simpa [mul_comm] using h
  exact absurd (hmain.trans_lt hfinal) (lt_irrefl _)

/-- **Local extinction from every rule reached from `o`**: on a productive skeleton, for a strictly
positive law with `ρ_loc(o) ≤ 1`, `q(R, {o}) = 1` at every rule `R` reachable from `o` (the class of
`o` included). No irreducibility. -/
theorem localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} (hloc : G.localRate Q.rows o ≤ 1) {R : V}
    (hR : G.Reach o R) : G.localExtinctionProb Q.rows {o} R = 1 :=
  eq_one_of_reach_of_generatingMap_eq hQ (fun S => localExtinctionProb_le_one Q {o} S)
    (generatingMap_localExtinctionProb Q {o}) hR
    (localExtinctionProb_singleton_self_eq_one_of_localRate_le_one hG hQ hloc)

/-- **A rule that does not reach `o` visits it finitely often**: for a law, `q(R, {o}) = 1` at
every rule `R` from which `o` is not reachable. -/
theorem localExtinctionProb_singleton_eq_one_of_not_reach (Q : G.ProperLaw) {R o : V}
    (h : ¬ G.Reach R o) : G.localExtinctionProb Q.rows {o} R = 1 :=
  le_antisymm (localExtinctionProb_le_one Q {o} R)
    ((avoidanceVector_eq_one_of_not_reach Q h).symm.le.trans
      (avoidanceVector_le_localExtinctionProb Q.rows {o} R))

/-- **Park certificates of local rate at most one on the class of `o`**: for a strictly positive
law, `ρ_loc(o) ≤ 1` iff some `y`, positive and finite on the class `C(o)` of `o`, has
`M_Q|_{C(o)} • y ≤ y`. No productivity, no irreducibility. -/
theorem localRate_le_one_iff_exists_restrict_smul_le {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (o : V) :
    G.localRate Q.rows o ≤ 1 ↔ ∃ y : G.component o → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧
      (G.meanMatrix Q.rows).restrict (G.component o) • y ≤ y := by
  rw [localRate_eq, ← convergenceNorm_restrict_component]
  by_cases hcyc : Relation.TransGen G.Refs o o
  · rw [← (isIrreducible_restrict_component hQ hcyc).exists_smul_le_self_iff]
    exact ⟨fun ⟨y, h0, h1, h2⟩ => ⟨y, fun S => pos_iff_ne_zero.2 (h0 S), h1, h2⟩,
      fun ⟨y, h0, h1, h2⟩ => ⟨y, fun S => (h0 S).ne', h1, h2⟩⟩
  · have hzero : ∀ a b : G.component o,
        (G.meanMatrix Q.rows).restrict (G.component o) a b = 0 := by
      intro a b
      by_contra h
      rw [NonnegKernel.restrict_apply] at h
      obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q.rows a b).1 h
      exact hcyc (Relation.TransGen.trans_left (Relation.TransGen.trans_right
        (mem_component_iff.1 a.2).1 (Relation.TransGen.single ⟨p, hp⟩))
        (mem_component_iff.1 b.2).2)
    constructor
    · intro _
      refine ⟨1, fun _ => one_pos, fun _ => ENNReal.one_ne_top, fun a => ?_⟩
      rw [NonnegKernel.smul_apply]
      simp [hzero]
    · intro _
      refine NonnegKernel.convergenceNorm_le_one fun n => ?_
      rcases n with _ | n
      · rw [pow_zero, NonnegKernel.one_apply_self]
      · rw [pow_succ, NonnegKernel.mul_apply]
        simp [hzero]

/-- **A Park certificate on the class of `o` certifies local extinction at `o`**: on a productive
skeleton, for a strictly positive law, if some `y`, positive and finite on the class `C(o)` of
`o`, has `M_Q|_{C(o)} • y ≤ y`, then `q(R, {o}) = 1` at every rule `R` reachable from `o` (the
class included). No irreducibility. -/
theorem localExtinctionProb_singleton_eq_one_of_restrict_smul_le (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} {y : G.component o → ℝ≥0∞}
    (hpos : ∀ S, 0 < y S) (htop : ∀ S, y S ≠ ⊤)
    (hy : (G.meanMatrix Q.rows).restrict (G.component o) • y ≤ y) {R : V} (hR : G.Reach o R) :
    G.localExtinctionProb Q.rows {o} R = 1 :=
  localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one hG hQ
    ((localRate_le_one_iff_exists_restrict_smul_le hQ o).2 ⟨y, hpos, htop, hy⟩) hR

/-- Truncating the mean matrix to the rules of a finite set `F` that lie in the class of `o` does
not lower the masses of the paths into `o` from a rule reachable from `o`. -/
theorem truncation_pow_apply_le_filter_component (Q : ∀ R, G.Production R → ℝ≥0∞)
    (F : Finset V) (o : V) [DecidablePred (· ∈ G.component o)] (n : ℕ) {i : V}
    (hi : G.Reach o i) :
    (((G.meanMatrix Q).truncation F) ^ n) i o ≤
      (((G.meanMatrix Q).truncation (F.filter (· ∈ G.component o))) ^ n) i o := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', NonnegKernel.mul_apply, NonnegKernel.mul_apply]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h1 : (G.meanMatrix Q).truncation F i j = 0
    · simp [h1]
    by_cases h2 : ((G.meanMatrix Q).truncation F ^ n) j o = 0
    · simp [h2]
    have hFij : i ∈ F ∧ j ∈ F := by
      by_contra h
      exact h1 (by simp [NonnegKernel.truncation, h])
    have hKij : G.meanMatrix Q i j ≠ 0 := by
      rwa [NonnegKernel.truncation_apply_of_mem _ hFij.1 hFij.2] at h1
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q i j).1 hKij
    have hij : G.Reach i j := Relation.ReflTransGen.single ⟨p, hp⟩
    have hjo : G.Reach j o := reach_of_meanMatrix_pow_ne_zero Q (n := n) fun h => h2
      (le_antisymm ((NonnegKernel.pow_le_pow_of_le (NonnegKernel.truncation_le _ F) n j o).trans
        h.le) zero_le)
    have hoj : G.Reach o j := hi.trans hij
    have hiC : i ∈ G.component o := mem_component_iff.2 ⟨hi, hij.trans hjo⟩
    have hjC : j ∈ G.component o := mem_component_iff.2 ⟨hoj, hjo⟩
    rw [NonnegKernel.truncation_apply_of_mem _ hFij.1 hFij.2,
      NonnegKernel.truncation_apply_of_mem _ (Finset.mem_filter.2 ⟨hFij.1, hiC⟩)
        (Finset.mem_filter.2 ⟨hFij.2, hjC⟩)]
    exact mul_le_mul' le_rfl (ih hoj)

/-- **Local rate above one is witnessed by finitely many rules of the class of `o`**: on a
productive skeleton, for a strictly positive law with `ρ_loc(o) > 1`, some finite set `F` of rules
of the class of `o` carries a law (the rows of `Q` read on `F`) that does not finish from some rule
of `F`. -/
theorem exists_finset_subset_component_extinctionVector_componentSkeleton_lt_one
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V}
    (hloc : 1 < G.localRate Q.rows o) :
    ∃ F : Finset V, (∀ R ∈ F, R ∈ G.component o) ∧ ∃ R : (F : Set V),
      (G.componentSkeleton F).extinctionVector (fun R p => Q.rows R.1 p) R < 1 := by
  classical
  set K := G.meanMatrix Q.rows with hK
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_iSup_truncation, lt_iSup_iff] at hloc
  obtain ⟨F₀, hF₀⟩ := hloc
  set F := F₀.filter (· ∈ G.component o) with hFdef
  have hF : 1 < (K.truncation F).convergenceNorm o := by
    refine hF₀.trans_le (limsup_le_limsup (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
      (by isBoundedDefault))
    exact ENNReal.rpow_le_rpow (truncation_pow_apply_le_filter_component Q.rows F₀ o n
      Relation.ReflTransGen.refl) (by positivity)
  have ho : o ∈ F := by
    by_contra ho
    refine absurd hF (not_lt.2 (NonnegKernel.convergenceNorm_le_one fun n => ?_))
    cases n with
    | zero => rw [pow_zero, NonnegKernel.one_apply_self]
    | succ n =>
      rw [pow_succ', NonnegKernel.mul_apply]
      refine le_of_eq_of_le ?_ zero_le_one
      refine ENNReal.tsum_eq_zero.2 fun j => ?_
      simp [NonnegKernel.truncation, ho]
  let QA : (G.componentSkeleton F).ProperLaw := ⟨fun R => Q.productionLaw R.1⟩
  have hQA : QA.rows = fun R p => Q.rows R.1 p := rfl
  have hpos : ∀ R, 0 < (G.componentSkeleton F).extinctionVector QA.rows R := fun R =>
    lt_of_lt_of_le (extinctionVector_pos (fun R p => (hQ R p).ne') (hG R))
      (by rw [hQA]; exact extinctionVector_le_componentSkeleton Q _ R)
  have hrate : 1 < (G.componentSkeleton F).localRate QA.rows ⟨o, ho⟩ := by
    rw [localRate_eq, hQA, meanMatrix_componentSkeleton,
      NonnegKernel.convergenceNorm_restrict_eq_truncation]
    exact hF
  have hnfin : ¬ (G.componentSkeleton F).IsFinishing QA.rows := fun hfin =>
    absurd ((isFinishing_iff_forall_localRate_le_one_of_pos QA hpos).1 hfin ⟨o, ho⟩)
      (not_le.2 hrate)
  rw [IsFinishing, funext_iff, not_forall] at hnfin
  obtain ⟨R, hR⟩ := hnfin
  exact ⟨F, fun S hS => (Finset.mem_filter.1 hS).2, R,
    lt_of_le_of_ne (extinctionVector_le_one QA R) hR⟩

/-- **Local survival from the rules that reach `o`, above local rate one, with no
irreducibility**: on a productive skeleton, for a strictly positive law with `ρ_loc(o) > 1`,
`q(R, {o}) < 1` at every rule `R` that reaches `o`. By a supersolution on the segment from `𝟙` to
the finishing probabilities of a finite set of rules of the class of `o`. -/
theorem localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o : V} (hloc : 1 < G.localRate Q.rows o) {R : V}
    (hR : G.Reach R o) : G.localExtinctionProb Q.rows {o} R < 1 := by
  have hℓ1 : G.localExtinctionProb Q.rows {o} ≤ 1 := fun S => localExtinctionProb_le_one Q {o} S
  have hfix := generatingMap_localExtinctionProb Q {o}
  obtain ⟨F, hFC, R₀, hR₀⟩ :=
    exists_finset_subset_component_extinctionVector_componentSkeleton_lt_one hG hQ hloc
  set qA := (G.componentSkeleton F).extinctionVector (fun R p => Q.rows R.1 p) with hqA
  let QA : (G.componentSkeleton F).ProperLaw := ⟨fun R => Q.productionLaw R.1⟩
  have hqA1 : qA ≤ 1 := extinctionVector_le_one QA
  set y : V → ℝ≥0∞ := fun S => min 1 (⨅ h : S ∈ F, qA ⟨S, h⟩) with hydef
  have hyin : ∀ S (h : S ∈ F), y S = qA ⟨S, h⟩ := fun S h => by
    simp only [hydef, iInf_pos h]
    exact min_eq_right (hqA1 _)
  have hyout : ∀ S, S ∉ F → y S = 1 := fun S h => by
    simp only [hydef, iInf_neg h]
    exact min_eq_left le_top
  have hy1 : y ≤ 1 := fun S => min_le_left _ _
  have hTy : G.generatingMap Q.rows y ≤ y := fun S => by
    by_cases hS : S ∈ F
    · have hfixA := congrFun (generatingMap_extinctionVector (G := G.componentSkeleton F)
        (fun R p => Q.rows R.1 p)) ⟨S, hS⟩
      rw [← hqA] at hfixA
      rw [hyin S hS, generatingMap_apply]
      conv_rhs => rw [← hfixA]
      rw [generatingMap_apply]
      refine le_of_eq (tsum_congr fun p => ?_)
      congr 1
      have hsplit := prod_mult_eq_componentSkeleton_mul (F : Set V) (R := ⟨S, hS⟩) p y
      rw [Finset.prod_eq_one ?_, mul_one] at hsplit
      swap
      · intro U hU
        rw [hyout U ((@Finset.mem_filter V (fun x => x ∉ (F : Set V))
          (fun a => @instDecidableNot _ (Classical.propDecidable _)) _ _).mp hU).2, one_pow]
      rw [hsplit]
      simp only [Finsupp.prod]
      exact Finset.prod_congr rfl fun U _ => by rw [hyin U U.2]
    · rw [hyout S hS]
      calc G.generatingMap Q.rows y S ≤ G.generatingMap Q.rows 1 S :=
            (G.generatingMap Q.rows).monotone hy1 S
        _ = 1 := by rw [generatingMap_one]; rfl
  -- the scale `c`: positive, at most one, and below every `1 − a_{{o}}` on `F`
  set a := G.avoidanceVector Q.rows {o} with hadef
  set c : ℝ≥0∞ := min 1 (F.inf fun S => 1 - a S) with hcdef
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc0 : c ≠ 0 := by
    refine (lt_min zero_lt_one ((Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun S hS => ?_)).ne'
    exact tsub_pos_of_lt
      (avoidanceVector_lt_one_of_reach hQ (mem_component_iff.1 (hFC S hS)).2)
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  set z : V → ℝ≥0∞ := fun S => (1 - c) + c * y S with hzdef
  have hTz : G.generatingMap Q.rows z ≤ z := fun S => by
    calc G.generatingMap Q.rows z S
        ≤ ∑' p, Q.rows S p * ((1 - c) + c * (G.mult S p).prod fun U k => y U ^ k) := by
          rw [generatingMap_apply]
          exact ENNReal.tsum_le_tsum fun p =>
            mul_le_mul' le_rfl (Finsupp.prod_pow_segment_le _ hy1 hc1)
      _ = (1 - c) + c * G.generatingMap Q.rows y S := by
          simp only [mul_add, ENNReal.tsum_add, generatingMap_apply]
          rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul, ← ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun p => mul_left_comm _ _ _
      _ ≤ z S := add_le_add le_rfl (mul_le_mul' le_rfl (hTy S))
  have haz : a ≤ z := fun S => by
    by_cases hS : S ∈ F
    · have hcS : c ≤ 1 - a S := (min_le_right _ _).trans (Finset.inf_le hS)
      calc a S = 1 - (1 - a S) :=
            (ENNReal.sub_sub_cancel ENNReal.one_ne_top (avoidanceVector_le_one Q.rows _ S)).symm
        _ ≤ 1 - c := tsub_le_tsub_left hcS 1
        _ ≤ z S := le_self_add
    · simp only [hzdef, hyout S hS, mul_one, tsub_add_cancel_of_le hc1]
      exact avoidanceVector_le_one Q.rows _ S
  have hℓz := localExtinctionProb_le_of_generatingMap_le Q.rows {o} hTz haz
  have hR₀lt : G.localExtinctionProb Q.rows {o} R₀ < 1 := by
    refine (hℓz R₀).trans_lt ?_
    have hyR : y R₀ = qA R₀ := hyin R₀ R₀.2
    simp only [hzdef, hyR]
    calc (1 - c) + c * qA R₀ < (1 - c) + c := by
          refine ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ?_
          have h := ENNReal.mul_lt_mul_left hc0 hctop hR₀
          simpa [mul_comm] using h
      _ = 1 := tsub_add_cancel_of_le hc1
  refine lt_of_le_of_ne (hℓ1 R) fun h => ?_
  exact (eq_one_of_reach_of_generatingMap_eq hQ hℓ1 hfix
    (hR.trans (mem_component_iff.1 (hFC R₀ R₀.2)).1) h ▸ hR₀lt).false

/-- **Local extinction at `o` from `o` is local rate at most one**: on a productive skeleton, for
a strictly positive law, `q(o, {o}) = 1` iff `ρ_loc(o) ≤ 1`. No irreducibility. -/
theorem localExtinctionProb_singleton_self_eq_one_iff (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (o : V) :
    G.localExtinctionProb Q.rows {o} o = 1 ↔ G.localRate Q.rows o ≤ 1 :=
  ⟨fun h => not_lt.1 fun hlt =>
    (h ▸ localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach hG hQ hlt
      Relation.ReflTransGen.refl).false,
    localExtinctionProb_singleton_self_eq_one_of_localRate_le_one hG hQ⟩

/-- **Local extinction at `o` from `o` has a Park certificate on the class of `o`**: on a
productive skeleton, for a strictly positive law, `q(o, {o}) = 1` iff some `y`, positive and
finite on the class `C(o)`, has `M_Q|_{C(o)} • y ≤ y`. No irreducibility. -/
theorem localExtinctionProb_singleton_self_eq_one_iff_exists_restrict_smul_le
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (o : V) :
    G.localExtinctionProb Q.rows {o} o = 1 ↔ ∃ y : G.component o → ℝ≥0∞, (∀ S, 0 < y S) ∧
      (∀ S, y S ≠ ⊤) ∧ (G.meanMatrix Q.rows).restrict (G.component o) • y ≤ y := by
  rw [localExtinctionProb_singleton_self_eq_one_iff hG hQ,
    localRate_le_one_iff_exists_restrict_smul_le hQ]

/-- **Local survival at `o` from `o` has a finite certificate**: on a productive skeleton, for a
strictly positive law, `q(o, {o}) < 1` iff the mean matrix truncated to some finite set of rules
has convergence norm above one at `o`. No irreducibility. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_exists_finset (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (o : V) :
    G.localExtinctionProb Q.rows {o} o < 1 ↔
      ∃ F : Finset V, 1 < ((G.meanMatrix Q.rows).truncation F).convergenceNorm o := by
  have key := localExtinctionProb_singleton_self_eq_one_iff hG hQ o
  rw [← lt_iSup_iff, ← NonnegKernel.convergenceNorm_eq_iSup_truncation, ← localRate_eq]
  constructor
  · exact fun h => not_le.1 fun hle => h.ne (key.2 hle)
  · exact fun h => lt_of_le_of_ne (localExtinctionProb_le_one Q {o} o) fun h' =>
      (not_le.2 h) (key.1 h')

/-- **Local rate above one gives local survival at `o`**: on a productive skeleton, for a strictly
positive law, `ρ_loc(o) > 1` implies local survival at `o`. No irreducibility. -/
theorem hasLocalSurvival_of_one_lt_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {o : V} (hloc : 1 < G.localRate Q.rows o) :
    G.HasLocalSurvival Q.rows o :=
  ⟨o, localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach hG hQ hloc
    Relation.ReflTransGen.refl⟩

end CountableSkeleton

end PricedGrammars

end
