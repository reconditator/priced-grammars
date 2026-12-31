/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GreenFloorGrowth
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LocalSurvival

/-!
# Hub floors from the means: depth bounds, class D, finite laws, and the rates under a floor

For a law `Q` on a countable skeleton, the tree system `T_Q` read at the indicator of the rules
outside a set `A`, `T_Q^n(𝟙_{Aᶜ})(R)`, is read as the probability that the derivation from `R`
has no `A`-node at depth `n`; the iterates of the tree system with `A` killed,
`(avoidanceMap Q A)^[n+1] 𝟙`, as the probability of no `A`-node at depths `0, …, n`; and the
avoidance vector as the probability of no `A`-node at all (these are readings, not declarations).
With at most `bd` references per production, a node has at most `bd^n` descendants at depth `n`, so
the mean number of `A`-nodes at depth `n` is at most `bd^n` times the probability of one:
`(M_Q^n 𝟙_A)(R) ≤ bd^n (1 − T_Q^n(𝟙_{Aᶜ})(R))`. This turns a hub of the mean matrix into a hub
floor (class D has one), a uniform return of the means into a uniform return in probability, and
a finite irreducible strictly positive law has a hub floor at every rule.

Conversely, under a hub floor at `o` with constant `c`, every rule `R` has
`c ≤ 1 − a_{{o}}(R) ≤ G(R, o)` (the tree-law visitation of `Q`), so
`c (M_Q^k 𝟙)(s) ≤ Σ_{j ≥ k} M_Q^j(s, o)`. In the derivation from `o` cut below its next `o`-nodes,
every depth `≥ 1` holds in the mean at most `frm_o(1)/c` nodes of rules other than `o`; so a
first-return mass at most one keeps the global rate at `o` at most one, a law that finishes from `o`
has `ρ_glob(o) ≤ 1`, and cell 5 is empty. At an irreducible mean matrix a uniform return of the
means to a finite rule set makes the global rate equal the local rate.

## Main results

* `Finsupp.sum_mul_tsub_le_degree_mul_tsub_prod` — `Σ_a f(a)(1 − x_a) ≤ |f| (1 − Π_a x_a^{f(a)})`
  for `x ≤ 1`.
* `CountableSkeleton.meanMatrix_pow_smul_indicator_le` — at most `bd` references per production, a
  law: `(M_Q^n 𝟙_A)(R) ≤ bd^n (1 − T_Q^n(𝟙_{Aᶜ})(R))`.
* `CountableSkeleton.iterate_avoidanceMap_le_iterate_generatingMap` — a law, `j ≤ m`: the
  probability of no `A`-node at depths `≤ m` is at most that of none at depth `j`.
* `CountableSkeleton.le_mul_one_sub_iterate_avoidanceMap_of_le_sum` — at most `bd` references per
  production, a law: an expected mass `≥ c` on a finite `V₀` within `n₀` generations gives a
  `V₀`-node within `n₀` generations with probability `≥ c / Σ_{j ≤ n₀} bd^j`.
* `CountableSkeleton.le_pow_mul_one_sub_iterate_of_isHub` — at most `bd` references per production,
  a law, a hub `M_Q^n(R, o) ≥ c`: an `o`-node at depth `n` with probability `≥ c / bd^n`.
* `CountableSkeleton.hasHubFloor_of_isDoeblin`, `CountableSkeleton.IsClassD.hasHubFloor` —
  at most `bd` references per production and a Doeblin condition (in particular class D) give a hub
  floor.
* `CountableSkeleton.exists_hubFloor_of_finite`, `CountableSkeleton.hasHubFloor_of_finite` —
  finitely many rules, a strictly positive law with irreducible mean matrix: a hub floor at every
  rule.
* `CountableSkeleton.lt_one_sub_avoidanceVector_iff`,
  `CountableSkeleton.exists_half_lt_one_sub_iterate_of_hubFloor` — a strict lower bound on the
  probability of an `A`-node is witnessed at a finite depth; under a hub floor `c`, the
  probability of an `o`-node within some finite depth exceeds `c/2` at every rule.
* `CountableSkeleton.one_sub_avoidanceVector_le_treeLawVisitation`,
  `CountableSkeleton.mul_pow_smul_one_le_tsum_of_hubFloor` — a law: `1 − a_{{o}}(R) ≤ G(R, o)`;
  under a hub floor `c` at `o`, `c (M_Q^k 𝟙)(s) ≤ Σ_m M_Q^{k+m}(s, o)`.
* `CountableSkeleton.globalRate_le_one_of_hubFloor` — a law with a hub floor at `o` and
  `frm_o(1) ≤ 1` has `ρ_glob(o) ≤ 1`.
* `CountableSkeleton.globalRate_le_one_of_hubFloor_of_extinctionVector_eq_one`,
  `CountableSkeleton.not_isCell5_of_hubFloor` — a law with a hub floor at `o`: if it finishes from
  `o` then `ρ_glob(o) ≤ 1`, so it is not in cell 5.
* `CountableSkeleton.globalRate_eq_localRate_of_le_sum` — irreducible mean matrix, a uniform
  return of the means to a finite rule set: `ρ_glob = ρ_loc` at every rule.
* `CountableSkeleton.meanMatrix_smul_one_le_of_refsBoundedBy_one`,
  `CountableSkeleton.meanMatrix_smul_one_lt_one_of_mult_eq_zero` — at most one reference per
  production, a law: `M_Q 𝟙 ≤ 𝟙`, with strict inequality at a rule with a terminal production of
  positive mass.

## Modeling decisions

* A hub floor at a named rule `o` with constant `c` is the pair of hypotheses `0 < c` and
  `∀ R, c + avoidanceVector Q {o} R ≤ 1`, the references of `CountableSkeleton.HasHubFloor`.
* "An `A`-node at depth `n`" is read through `T_Q^n(𝟙_{Aᶜ})`, "within `n` generations" through
  `(avoidanceMap Q A)^[n+1] 𝟙`; no law on infinite derivations is used.
* The uniform return counts generations `0, …, n₀` and is a hypothesis on the means only.

## Scope

* "Finitely many derivation prefixes" witnessing a hub floor is read as one finite depth `n` at
  which the killed iterate already exceeds `c/2`; an enumeration of the prefixes (finite where
  every rule has finitely many productions) is not a declaration here.
* The emptiness of cell 4 and cell 6 under a hub floor, and "global survival forces infinitely
  many visits to the core rule set", need the law of the derivation tree and are not stated here.
* That boundedly many references per production are needed for a hub of the means to give a hub
  floor is a witness grammar (`CountableSkeleton.UnboundedHubWitness.not_hasHubFloor`), not a
  statement here.

## Tags

countable skeleton, hub floor, class D, Doeblin, depth, tree-law visitation, global rate, local
rate, first-return mass, cell 5
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Finsupp

/-- **The largest factor bounds the sum of the defects**: for `f : α →₀ ℕ` and `x ≤ 1`,
`Σ_a f(a)(1 − x_a) ≤ |f| (1 − Π_a x_a^{f(a)})`. -/
theorem sum_mul_tsub_le_degree_mul_tsub_prod {α : Type*} (f : α →₀ ℕ) {x : α → ℝ≥0∞}
    (hx : ∀ a, x a ≤ 1) :
    ∑ a ∈ f.support, (f a : ℝ≥0∞) * (1 - x a) ≤
      (f.degree : ℝ≥0∞) * (1 - f.prod fun a k => x a ^ k) := by
  classical
  have key : ∀ a ∈ f.support, (f.prod fun a k => x a ^ k) ≤ x a := fun a ha => by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ ha]
    calc x a ^ f a * ∏ b ∈ f.support.erase a, x b ^ f b ≤ x a ^ f a * 1 :=
          mul_le_mul' le_rfl (Finset.prod_le_one' fun b _ => pow_le_one' (hx b) _)
      _ ≤ x a := by
          rw [mul_one]
          exact pow_le_of_le_one bot_le (hx a) (Finsupp.mem_support_iff.1 ha)
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun a ha => mul_le_mul' le_rfl (tsub_le_tsub_left (key a ha) 1)

end Finsupp

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Depth bounds from the means -/

/-- The product `Π_S x_S^{c_p(S)}` of a production's references is at most one where `x ≤ 1`. -/
theorem prod_mult_pow_le_one {R : V} (p : G.Production R) {x : V → ℝ≥0∞} (hx : x ≤ 1) :
    ((G.mult R p).prod fun S k => x S ^ k) ≤ 1 :=
  Finset.prod_le_one' fun S _ => pow_le_one' (hx S) _

/-- The iterates of the tree system from a vector `≤ 1` stay `≤ 1`, for a law. -/
theorem iterate_generatingMap_le_one (Q : G.ProperLaw) {x : V → ℝ≥0∞} (hx : x ≤ 1) (n : ℕ) :
    (G.generatingMap Q.rows)^[n] x ≤ 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((G.generatingMap Q.rows).monotone ih).trans (generatingMap_one Q).le

/-- **The defects of the children are at most `bd` times the defect of the node**: for a law
with at most `bd` references per production and `x ≤ 1`,
`(M_Q (𝟙 − x))(R) ≤ bd (1 − T_Q(x)(R))`. -/
theorem meanMatrix_smul_one_sub_le {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    {x : V → ℝ≥0∞} (hx : x ≤ 1) (R : V) :
    (G.meanMatrix Q.rows • fun S => 1 - x S) R ≤
      (bd : ℝ≥0∞) * (1 - G.generatingMap Q.rows x R) := by
  set P : G.Production R → ℝ≥0∞ := fun p => (G.mult R p).prod fun S k => x S ^ k with hP
  have hP1 : ∀ p, P p ≤ 1 := fun p => prod_mult_pow_le_one p hx
  rw [meanMatrix_smul_apply, generatingMap_apply]
  calc ∑' p, Q.rows R p * ∑ S ∈ (G.mult R p).support, ((G.mult R p S : ℕ) : ℝ≥0∞) * (1 - x S)
      ≤ ∑' p, (bd : ℝ≥0∞) * (Q.rows R p * (1 - P p)) := ENNReal.tsum_le_tsum fun p => by
        rw [mul_left_comm]
        refine mul_le_mul' le_rfl ((Finsupp.sum_mul_tsub_le_degree_mul_tsub_prod _ hx).trans ?_)
        exact mul_le_mul' (by exact_mod_cast hbd R p) le_rfl
    _ = (bd : ℝ≥0∞) * ∑' p, Q.rows R p * (1 - P p) := ENNReal.tsum_mul_left
    _ ≤ (bd : ℝ≥0∞) * (1 - ∑' p, Q.rows R p * P p) := by
        refine mul_le_mul' le_rfl (ENNReal.le_sub_of_add_le_left ?_ ?_)
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top
            ((ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (hP1 p)).trans
              (Q.tsum_rows R).le)
        · rw [← ENNReal.tsum_add]
          refine le_of_eq ?_
          calc ∑' p, (Q.rows R p * P p + Q.rows R p * (1 - P p))
              = ∑' p, Q.rows R p := tsum_congr fun p => by
                rw [← mul_add, add_tsub_cancel_of_le (hP1 p), mul_one]
            _ = 1 := Q.tsum_rows R

/-- **The mean number of `A`-nodes at depth `n` against the probability of one**: for a law with
at most `bd` references per production, `(M_Q^n 𝟙_A)(R) ≤ bd^n (1 − T_Q^n(𝟙_{Aᶜ})(R))`; the second
factor reads as the probability of an `A`-node at depth `n` of the derivation from `R`. -/
theorem meanMatrix_pow_smul_indicator_le {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    (A : Set V) (n : ℕ) (R : V) :
    (G.meanMatrix Q.rows ^ n • A.indicator 1) R ≤
      (bd : ℝ≥0∞) ^ n * (1 - (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) R) := by
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_smul, pow_zero, one_mul, Function.iterate_zero_apply]
    by_cases hR : R ∈ A
    · simp [hR]
    · simp [hR]
  | succ n ih =>
    have hx : (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) ≤ 1 :=
      iterate_generatingMap_le_one Q (fun S => Set.indicator_le_self' (fun _ _ => zero_le) S) n
    rw [(NonnegKernel.pow_succ_smul _ n _).2, Function.iterate_succ_apply']
    calc (G.meanMatrix Q.rows • (G.meanMatrix Q.rows ^ n • A.indicator 1)) R
        ≤ (G.meanMatrix Q.rows • fun S => (bd : ℝ≥0∞) ^ n *
            (1 - (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) S)) R :=
          NonnegKernel.smul_mono_right _ (fun S => ih S) R
      _ = (bd : ℝ≥0∞) ^ n * (G.meanMatrix Q.rows • fun S =>
            1 - (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) S) R := by
          simpa using NonnegKernel.pow_smul_const_mul_apply (G.meanMatrix Q.rows) 1
            ((bd : ℝ≥0∞) ^ n) (fun S => 1 - (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) S) R
      _ ≤ (bd : ℝ≥0∞) ^ n * ((bd : ℝ≥0∞) *
            (1 - G.generatingMap Q.rows ((G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1)) R)) :=
          mul_le_mul' le_rfl (meanMatrix_smul_one_sub_le hbd Q hx R)
      _ = _ := by rw [pow_succ, mul_assoc]

/-- **No `A`-node within `m` generations is no more likely than none at a depth `j ≤ m`**: for a
law, `(avoidanceMap Q A)^[m+1] 𝟙 ≤ T_Q^j(𝟙_{Aᶜ})` whenever `j ≤ m`. -/
theorem iterate_avoidanceMap_le_iterate_generatingMap (Q : G.ProperLaw) (A : Set V) {j m : ℕ}
    (h : j ≤ m) :
    (G.avoidanceMap Q.rows A)^[m + 1] 1 ≤ (G.generatingMap Q.rows)^[j] (Aᶜ.indicator 1) := by
  induction j generalizing m with
  | zero =>
    intro R
    rw [Function.iterate_zero_apply]
    by_cases hR : R ∈ A
    · rw [Function.iterate_succ_apply', avoidanceMap_apply, if_pos hR]
      exact zero_le
    · rw [Set.indicator_of_mem (show R ∈ Aᶜ from hR)]
      exact avoidanceMap_iterate_le_one Q A (m + 1) R
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro R
      rw [Function.iterate_succ_apply', avoidanceMap_apply,
        Function.iterate_succ_apply' (G.generatingMap Q.rows)]
      split_ifs
      · exact zero_le
      · exact (G.generatingMap Q.rows).monotone (ih (m := m) (by omega)) R

/-- For a law, the avoidance vector lies below every finite-depth avoidance iterate `T_Q^n(𝟙_{Aᶜ})`.
-/
theorem avoidanceVector_le_iterate_generatingMap (Q : G.ProperLaw) (A : Set V) (n : ℕ) :
    G.avoidanceVector Q.rows A ≤ (G.generatingMap Q.rows)^[n] (Aᶜ.indicator 1) :=
  (iInf_le (fun m : ℕ => (G.avoidanceMap Q.rows A)^[m] 1) (n + 1)).trans
    (iterate_avoidanceMap_le_iterate_generatingMap Q A le_rfl)

/-- **The mean mass on a finite set within `n₀` generations against the probability of a visit**:
for a law with at most `bd` references per production and a finite rule set `V₀`,
`Σ_{j ≤ n₀} Σ_{S ∈ V₀} M_Q^j(R, S) ≥ c` gives
`c ≤ (Σ_{j ≤ n₀} bd^j)(1 − (avoidanceMap Q V₀)^[n₀+1] 𝟙 (R))`: a `V₀`-node within `n₀`
generations with probability at least `c / Σ_{j ≤ n₀} bd^j`. -/
theorem le_mul_one_sub_iterate_avoidanceMap_of_le_sum {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) (V₀ : Finset V) (n₀ : ℕ) {c : ℝ≥0∞} {R : V}
    (h : c ≤ ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ V₀, (G.meanMatrix Q.rows ^ j) R S) :
    c ≤ (∑ j ∈ Finset.range (n₀ + 1), (bd : ℝ≥0∞) ^ j) *
      (1 - (G.avoidanceMap Q.rows (V₀ : Set V))^[n₀ + 1] 1 R) := by
  classical
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hcol : ∑ S ∈ V₀, (G.meanMatrix Q.rows ^ j) R S =
      (G.meanMatrix Q.rows ^ j • (V₀ : Set V).indicator 1) R := by
    rw [NonnegKernel.smul_apply, tsum_eq_sum (s := V₀) fun S hS => by
      simp [Set.indicator_of_notMem (show S ∉ (V₀ : Set V) from hS)]]
    exact Finset.sum_congr rfl fun S hS => by
      simp [Set.indicator_of_mem (show S ∈ (V₀ : Set V) from hS)]
  rw [hcol]
  refine (meanMatrix_pow_smul_indicator_le hbd Q _ j R).trans (mul_le_mul' le_rfl ?_)
  exact tsub_le_tsub_left (iterate_avoidanceMap_le_iterate_generatingMap Q _
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) R) 1

/-! ### Class D and finite laws have a hub floor -/

/-- The column of `o` of a kernel is its action on the indicator of `{o}`. -/
theorem _root_.NonnegKernel.smul_indicator_singleton_apply (K : NonnegKernel V) (o R : V) :
    (K • ({o} : Set V).indicator 1) R = K R o := by
  rw [NonnegKernel.smul_apply, tsum_eq_single o fun S hS => by
    simp [Set.indicator_of_notMem (show S ∉ ({o} : Set V) from hS)]]
  simp

/-- **A hub of the means gives an `o`-node at its depth**: for a law with at most `bd` references
per production and a hub `M_Q^n(R, o) ≥ c` at every rule, `c ≤ bd^n (1 − T_Q^n(𝟙_{{o}ᶜ})(R))`: an
`o`-node at depth `n` with probability at least `c / bd^n`. -/
theorem le_pow_mul_one_sub_iterate_of_isHub {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) {n : ℕ} {o : V} {c : ℝ≥0∞} (h : G.IsHub Q.rows n o c) (R : V) :
    c ≤ (bd : ℝ≥0∞) ^ n *
      (1 - (G.generatingMap Q.rows)^[n] (({o} : Set V)ᶜ.indicator 1) R) := by
  have hc := ((NonnegKernel.isDoeblin_pure_iff _ n c o).1 h).2.2 R
  rw [← NonnegKernel.smul_indicator_singleton_apply (G.meanMatrix Q.rows ^ n) o R] at hc
  exact hc.trans (meanMatrix_pow_smul_indicator_le hbd Q _ n R)

/-- A positive lower bound `c ≤ B (1 − a)` with `B < ∞` and `a ≤ 1` gives the floor
`c/B + a ≤ 1` with `c/B > 0`. -/
theorem div_pos_and_div_add_le_one {c B a : ℝ≥0∞} (hc : c ≠ 0) (hB : B ≠ ⊤) (ha : a ≤ 1)
    (h : c ≤ B * (1 - a)) : 0 < c / B ∧ c / B + a ≤ 1 := by
  have hB0 : B ≠ 0 := fun h0 => hc (le_antisymm (by simpa [h0] using h) bot_le)
  refine ⟨ENNReal.div_pos hc hB, ?_⟩
  have h1 : c / B ≤ 1 - a := by
    rw [ENNReal.div_le_iff hB0 hB, mul_comm]; exact h
  calc c / B + a ≤ 1 - a + a := add_le_add h1 le_rfl
    _ = 1 := tsub_add_cancel_of_le ha

/-- **Boundedly many references per production and a Doeblin condition give a hub floor**: for a law
with at most `bd` references per production whose mean matrix satisfies `M_Q^n(R, S) ≥ c 𝔡(S)`
(`n ≥ 1`, `c > 0`, `𝔡` a probability on the rules), some rule has a hub floor. -/
theorem hasHubFloor_of_isDoeblin {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V} (h : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    G.HasHubFloor Q.rows := by
  obtain ⟨hn, hc, hD⟩ := h
  obtain ⟨o, ho⟩ := 𝔡.support_nonempty
  have hhub : G.IsHub Q.rows n o (c * 𝔡 o) :=
    (NonnegKernel.isDoeblin_pure_iff _ n _ o).2
      ⟨hn, ENNReal.mul_pos hc.ne' ((PMF.mem_support_iff 𝔡 o).1 ho), fun R => hD R o⟩
  have hc0 : c * 𝔡 o ≠ 0 := (ENNReal.mul_pos hc.ne' ((PMF.mem_support_iff 𝔡 o).1 ho)).ne'
  have key : ∀ R, 0 < c * 𝔡 o / (bd : ℝ≥0∞) ^ n ∧
      c * 𝔡 o / (bd : ℝ≥0∞) ^ n + G.avoidanceVector Q.rows {o} R ≤ 1 := fun R =>
    div_pos_and_div_add_le_one hc0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd))
      (avoidanceVector_le_one _ _ R) ((le_pow_mul_one_sub_iterate_of_isHub hbd Q hhub R).trans
        (mul_le_mul' le_rfl (tsub_le_tsub_left
          (avoidanceVector_le_iterate_generatingMap Q _ n R) 1)))
  exact ⟨o, c * 𝔡 o / (bd : ℝ≥0∞) ^ n, (key o).1, fun R => (key R).2⟩

/-- **Class D has a hub floor**: a law in class D (only its boundedly many references per production
and its Doeblin condition are used). -/
theorem IsClassD.hasHubFloor {Q : G.ProperLaw} (h : G.IsClassD Q.rows) : G.HasHubFloor Q.rows := by
  obtain ⟨-, -, ⟨bd, hbd⟩, -, n, c, 𝔡, hD⟩ := h
  exact hasHubFloor_of_isDoeblin hbd Q hD

/-- **A finite irreducible strictly positive law has a hub floor at every rule**: with finitely many
rules, for a strictly positive law with irreducible mean matrix and any rule `o`, some `c > 0` has
`c + a_{{o}}(R) ≤ 1` at every rule `R`. -/
theorem exists_hubFloor_of_finite [Finite V] [Nonempty V] {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1 := by
  have hlt : ∀ R, G.avoidanceVector Q.rows {o} R < 1 := fun R =>
    avoidanceVector_lt_one_of_reach hpos ((Relation.TransGen.mono
      (fun a b h => (meanMatrix_ne_zero_iff_refs hpos a b).1 h) R o (hirr R o)).to_reflTransGen)
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max fun R => G.avoidanceVector Q.rows {o} R
  refine ⟨1 - G.avoidanceVector Q.rows {o} R₀, tsub_pos_of_lt (hlt R₀), fun R => ?_⟩
  calc 1 - G.avoidanceVector Q.rows {o} R₀ + G.avoidanceVector Q.rows {o} R
      ≤ 1 - G.avoidanceVector Q.rows {o} R + G.avoidanceVector Q.rows {o} R :=
        add_le_add (tsub_le_tsub_left (hR₀ R) 1) le_rfl
    _ = 1 := tsub_add_cancel_of_le (hlt R).le

/-- A finite irreducible strictly positive law with a rule has a hub floor. -/
theorem hasHubFloor_of_finite [Finite V] [Nonempty V] {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) : G.HasHubFloor Q.rows := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact ⟨o, exists_hubFloor_of_finite hpos hirr o⟩

/-! ### A hub floor is witnessed at a finite depth -/

/-- **A strict lower bound on the probability of an `A`-node is witnessed at a finite depth**: for
any row function, `a < 1 − a_A(R)` iff `a < 1 − (avoidanceMap Q A)^[n] 𝟙 (R)` for some `n`. -/
theorem lt_one_sub_avoidanceVector_iff (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) (R : V)
    (a : ℝ≥0∞) :
    a < 1 - G.avoidanceVector Q A R ↔ ∃ n, a < 1 - (G.avoidanceMap Q A)^[n] 1 R := by
  rw [avoidanceVector, iInf_apply, ENNReal.sub_iInf, lt_iSup_iff]

/-- **A hub floor is witnessed at a finite depth with half its constant**: under a hub floor `c`
at `o`, from every rule `R` some depth `n` has `c/2 < 1 − (avoidanceMap Q {o})^[n] 𝟙 (R)`: an
`o`-node within finitely many generations with probability above `c/2`. -/
theorem exists_half_lt_one_sub_iterate_of_hubFloor (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    {c : ℝ≥0∞} (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q {o} R ≤ 1) (R : V) :
    ∃ n, c / 2 < 1 - (G.avoidanceMap Q {o})^[n] 1 R := by
  have hc1 : c ≤ 1 := le_of_add_le_left (hfloor R)
  have hle : c ≤ 1 - G.avoidanceVector Q {o} R :=
    ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (avoidanceVector_le_one Q {o} R)) (hfloor R)
  exact (lt_one_sub_avoidanceVector_iff Q {o} R _).1
    ((ENNReal.half_lt_self hc.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hc1)).trans_le hle)

/-! ### Under a hub floor: the tree-law visitation and the rates -/

/-- **The probability of an `o`-node is at most the tree-law visitation**: for a law,
`1 − a_{{o}}(R) ≤ G(R, o) = Σ_n M_Q^n(R, o)`. -/
theorem one_sub_avoidanceVector_le_treeLawVisitation (Q : G.ProperLaw) (o R : V) :
    1 - G.avoidanceVector Q.rows {o} R ≤ (G.meanMatrix Q.rows).green R o := by
  have hgreen : (G.meanMatrix Q.rows).green R o =
      (G.meanMatrix Q.rows).potential (({o} : Set V).indicator 1) R := by
    rw [NonnegKernel.green_apply_eq_potential]
    congr 2
  rw [hgreen]
  by_cases hR : R = o
  · subst hR
    rw [avoidanceVector_of_mem _ (Set.mem_singleton R), tsub_zero, NonnegKernel.potential_eq]
    simp
  · exact (one_sub_avoidanceVector_le_potential Q o hR).trans
      (NonnegKernel.potential_taboo_smul_le_potential _ _ _ R)

/-- **Under a hub floor the mass at depth `k` is paid by later `o`-visits**: for a law with a hub
floor `c` at `o`, `c (M_Q^k 𝟙)(s) ≤ Σ_m M_Q^{k+m}(s, o)` for every `k` and every rule `s`. -/
theorem mul_pow_smul_one_le_tsum_of_hubFloor (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞}
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) (k : ℕ) (s : V) :
    c * (G.meanMatrix Q.rows ^ k • fun _ => (1 : ℝ≥0∞)) s ≤
      ∑' m, (G.meanMatrix Q.rows ^ (k + m)) s o :=
  NonnegKernel.mul_pow_smul_one_le_tsum_pow_apply (fun R =>
    (ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (avoidanceVector_le_one _ {o} R))
      (hfloor R)).trans (one_sub_avoidanceVector_le_treeLawVisitation Q o R)) k s

/-- **A hub floor with first-return mass at most one caps the global rate at one**: for a law with a
hub floor `c > 0` at `o` and `frm_o(1) ≤ 1`, `ρ_glob(o) ≤ 1`. -/
theorem globalRate_le_one_of_hubFloor (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞} (hc : 0 < c)
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1)
    (hfrm : G.firstReturnMass Q.rows o ≤ 1) : G.globalRate Q.rows o ≤ 1 :=
  NonnegKernel.rowGrowthRate_le_one_of_le_potential_taboo (fun R hR =>
    (ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (avoidanceVector_le_one _ {o} R))
      (hfloor R)).trans (one_sub_avoidanceVector_le_potential Q o hR)) hc.ne' hfrm

/-- **Under a hub floor a law that finishes from the hub has global rate at most one there**: for
every law with a hub floor `c > 0` at `o`, `q(o) = 1` gives `ρ_glob(o) ≤ 1`. -/
theorem globalRate_le_one_of_hubFloor_of_extinctionVector_eq_one (Q : G.ProperLaw) {o : V}
    {c : ℝ≥0∞} (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1)
    (h : G.extinctionVector Q.rows o = 1) : G.globalRate Q.rows o ≤ 1 :=
  globalRate_le_one_of_hubFloor Q hc hfloor (firstReturnMass_le_one_of_extinctionVector_eq_one Q h)

/-- **A hub floor empties cell 5**: a law with a hub floor `c > 0` at `o` does not both finish from
every rule and have `ρ_glob > 1` at every rule. -/
theorem not_isCell5_of_hubFloor (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞} (hc : 0 < c)
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) : ¬ G.IsCell5 Q.rows :=
  fun h => (h.1 o).not_ge
    (globalRate_le_one_of_hubFloor_of_extinctionVector_eq_one Q hc hfloor (congrFun h.2 o))

/-- **A uniform return of the means to a finite rule set fixes `ρ_glob = ρ_loc`**: for a row
function with irreducible mean matrix, a finite rule set `V₀`, `n₀` and `c ≠ 0` with
`c ≤ Σ_{j ≤ n₀} Σ_{S ∈ V₀} M_Q^j(R, S)` at every rule, the global rate equals the local rate at
every rule. -/
theorem globalRate_eq_localRate_of_le_sum {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (V₀ : Finset V) (n₀ : ℕ) {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∀ R, c ≤ ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ V₀, (G.meanMatrix Q ^ j) R S) (R : V) :
    G.globalRate Q R = G.localRate Q R :=
  hirr.rowGrowthRate_eq_convergenceNorm_of_le_sum V₀ n₀ hc h R

section

open NonnegKernel

/-- **A linear law has row masses at most one**: `(M_Q 𝟙)(R) ≤ 1` at every rule. -/
theorem meanMatrix_smul_one_le_of_refsBoundedBy_one (hlin : G.RefsBoundedBy 1)
    (Q : G.ProperLaw) : G.meanMatrix Q.rows • (1 : V → ℝ≥0∞) ≤ 1 := fun R => by
  have h := meanMatrix_smul_one_sub_le hlin Q (x := 0) (fun _ => zero_le) R
  simp only [Pi.zero_apply, tsub_zero, Nat.cast_one, one_mul] at h
  exact h.trans (by simp)

/-- **With at most one reference per production, a terminal production of positive mass makes its
row leak**: `(M_Q 𝟙)(R) < 1`. -/
theorem meanMatrix_smul_one_lt_one_of_mult_eq_zero (hlin : G.RefsBoundedBy 1)
    (Q : G.ProperLaw) {R : V} {p : G.Production R} (hp : G.mult R p = 0) (hQ : Q.rows R p ≠ 0) :
    (G.meanMatrix Q.rows • (1 : V → ℝ≥0∞)) R < 1 := by
  have h := meanMatrix_smul_one_sub_le hlin Q (x := 0) (fun _ => zero_le) R
  simp only [Pi.zero_apply, tsub_zero, Nat.cast_one, one_mul] at h
  have hg : Q.rows R p ≤ G.generatingMap Q.rows 0 R := by
    rw [generatingMap_apply]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum p)
    rw [hp, Finsupp.prod_zero_index, mul_one]
  refine h.trans_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_)
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hQ) hg).ne'

end

end CountableSkeleton

end PricedGrammars
