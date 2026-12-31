/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.OneCounterRates
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.FirstEntranceRadius
import PricedGrammars.Classical.NonnegKernel.SubharmonicFiniteIrreducible
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LinearComponentFinishing
import PricedGrammars.Countable.OneCounterFinishing
import PricedGrammars.Countable.OneCounterPricing

/-!
# The finishing criterion of one-counter laws at a nondegenerate interior, and productive skeletons

At a strictly positive law-homogeneous one-counter law with one rule per level, an irreducible mean
matrix and a nondegenerate interior (some interior production with a number of references other
than one), local rate at most one together with a dying killed walk forces every rule to be
productive. So the finishing criterion of `OneCounterPattern.isFinishing_oneCounter_iff` and its
reading `ρ_glob ≤ 1` hold at a nondegenerate interior with no productivity hypothesis.

The route is a mean count at the boundary rules `V₀`. Write `E` for the expected number of
core-rule leaves of a piece that are not productive (a potential under the taboo kernel). Where
the cut derivations finish, a rule that is not productive has `E ≥ 1`, because every production
of it references a rule that is not productive. On the finite set `V₀` this reads `u ≤ M^{V₀} u`
for the indicator `u` of the rules that are not productive; at convergence norm at most one an
irreducible finite kernel then fixes `u`, so a single rule that is not productive makes every
boundary rule not productive and `M^{V₀}` stochastic. A nondegenerate interior contradicts both.

## Main results

* `CountableSkeleton.potential_taboo_eq_tsum_mult` — any rows: the potential of
  `M • V₀.indicator w` under the taboo kernel splits at the root over productions and references.
* `CountableSkeleton.rowMass_le_potential_taboo_of_not_isProductive` — for a law, at a rule outside
  `V₀` that is not productive, the row mass `rm_{V₀}` is at most `E`.
* `CountableSkeleton.not_isProductive_and_smul_one_eq_of_not_productive` — for a law, `V₀` finite,
  `M^{V₀}` irreducible with convergence norm at most one, the cut derivations finishing from every
  rule outside `V₀` that is not productive: if the skeleton is not productive then no rule of
  `V₀` is productive and the rows of `M^{V₀}` sum to one.
* `OneCounterPattern.productive_of_not_isDegenerateInterior` — strictly positive,
  law-homogeneous, irreducible, nondegenerate interior, `ρ_loc ≤ 1` and a dying killed walk: the
  pattern is productive.
* `OneCounterPattern.isFinishing_oneCounter_iff_of_not_isDegenerateInterior`,
  `OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior` — the
  finishing criterion and its reading `ρ_glob = max(ρ_loc, mp_min) ≤ 1` at a nondegenerate
  interior, with no productivity hypothesis.

## Modeling decisions

* **Not productive** is `¬ CountableSkeleton.IsProductive`; the indicator of those rules is the
  vector counted at the core-rule leaves.
* **The boundary rules** `OneCounterPattern.boundaryRules` are the core rule set; the first-entrance
  mean matrix is `NonnegKernel.firstEntranceKernel` of the mean matrix there.
* **The finishing of the cut derivations** is the row mass `rm_{V₀}`; at the interior rules it is
  one when the killed walk dies (`OneCounterPattern.extinctionVector_le_rowMass_interiorRule`).

## Scope

* One rule per level, as for `OneCounterPattern.isFinishing_oneCounter_iff`.
* A strictly positive law and an irreducible mean matrix are kept; dropping either is not treated.
* A degenerate interior is not covered, and cannot be: the witness of
  `PricedGrammars.OneCounterPattern.OneCounterFinishingWitness.productive_needed_witness` has a
  degenerate interior, a skeleton that is not productive, `ρ_loc ≤ 1` and negative drift, and the
  law does not finish.

## Tags

one-counter pattern, finishing, productive, nondegenerate interior, first-entrance kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

/-- A series of a row summing to one against values at least one exceeds one when the row is
positive at a value above one. -/
theorem one_lt_tsum_mul_of_one_le {ι : Type*} {q g : ι → ℝ≥0∞} (hq : ∑' i, q i = 1)
    (hg : ∀ i, 1 ≤ g i) {i : ι} (hqi : q i ≠ 0) (hgi : 1 < g i) : 1 < ∑' j, q j * g j := by
  have hqt : q i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hq ▸ ENNReal.le_tsum i)
  calc (1 : ℝ≥0∞) = ∑' j, q j * 1 := by simp [hq]
    _ < ∑' j, q j * g j :=
      ENNReal.tsum_lt_tsum (by simp [hq]) (fun j => mul_le_mul' le_rfl (hg j))
        (ENNReal.mul_lt_mul_right hqi hqt hgi)

/-- A path of a relation from inside a set to outside it has a step leaving the set. -/
theorem exists_step_leaving_of_transGen {α : Type*} {r : α → α → Prop} {s : Set α} {a b : α}
    (h : Relation.TransGen r a b) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ x y, x ∈ s ∧ y ∉ s ∧ r x y := by
  induction h with
  | single hab => exact ⟨a, _, ha, hb, hab⟩
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ s
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The potential under the taboo kernel splits at the root**: for any rows `Q`, a set `V₀` and a
vector `w`, the potential `E` of `M • V₀.indicator w` under the taboo kernel at `V₀` is, at every
rule, the series over productions of `Q` times the references counted with `w` inside `V₀` and with
`E` outside. -/
theorem potential_taboo_eq_tsum_mult (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V)
    [DecidablePred (· ∈ V₀)] (w : V → ℝ≥0∞) (T : V) :
    ((G.meanMatrix Q).taboo V₀).potential (G.meanMatrix Q • V₀.indicator w) T =
      ∑' p, Q T p * ∑' S, (G.mult T p S : ℝ≥0∞) * (if S ∈ V₀ then w S else
        ((G.meanMatrix Q).taboo V₀).potential (G.meanMatrix Q • V₀.indicator w) S) := by
  set K := G.meanMatrix Q with hK
  set E := (K.taboo V₀).potential (K • V₀.indicator w) with hE
  have h := congrFun (NonnegKernel.potential_eq (K.taboo V₀) (K • V₀.indicator w)) T
  rw [← hE, Pi.add_apply, NonnegKernel.smul_apply, NonnegKernel.smul_apply,
    ← ENNReal.tsum_add] at h
  rw [h]
  have hS : ∀ S, K T S * V₀.indicator w S + K.taboo V₀ T S * E S =
      K T S * (if S ∈ V₀ then w S else E S) := by
    intro S
    by_cases hS : S ∈ V₀
    · simp [hS, NonnegKernel.taboo_apply_of_mem]
    · simp [hS, NonnegKernel.taboo_apply_of_notMem]
  rw [tsum_congr hS]
  simp only [hK, meanMatrix_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun S => by ring

/-- A product over a reference multiset of values at most one is at most the value at one of its
references. -/
theorem prod_pow_le_of_mem_support {f : V →₀ ℕ} {v : V → ℝ≥0∞} (hv : v ≤ 1) {S : V}
    (hS : S ∈ f.support) : (f.prod fun T k => v T ^ k) ≤ v S := by
  classical
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hS]
  calc v S ^ f S * ∏ T ∈ f.support.erase S, v T ^ f T ≤ v S ^ f S * 1 :=
        mul_le_mul' le_rfl (Finset.prod_le_one' fun T _ => pow_le_one' (hv T) _)
    _ ≤ v S := by
        rw [mul_one]
        exact pow_le_of_le_one bot_le (hv S) (Finsupp.mem_support_iff.1 hS)

open Classical in
/-- **The cut derivations finish no more often than they leave non-productive core-rule leaves**:
for a law and a set `V₀`, at a rule outside `V₀` that is not productive, the row mass `rm_{V₀}`
is at most the expected number of core-rule leaves of the piece that are not productive. -/
theorem rowMass_le_potential_taboo_of_not_isProductive (Q : G.ProperLaw) (V₀ : Set V) {T : V}
    (hT : T ∉ V₀) (hTp : ¬ G.IsProductive T) :
    G.rowMass Q.rows V₀ T ≤ ((G.meanMatrix Q.rows).taboo V₀).potential
      (G.meanMatrix Q.rows • V₀.indicator ({S | ¬ G.IsProductive S}.indicator 1)) T := by
  set w : V → ℝ≥0∞ := {S | ¬ G.IsProductive S}.indicator 1 with hw
  set E := ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator w)
    with hE
  set v : V → ℝ≥0∞ := fun S => if S ∉ V₀ ∧ ¬ G.IsProductive S then min 1 (E S) else 1 with hv
  have hv1 : v ≤ 1 := fun S => by
    simp only [hv]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hfix : (G.killedRegion V₀).generatingMap Q.rows v ≤ v := by
    intro R
    have hle1 : (G.killedRegion V₀).generatingMap Q.rows v R ≤ 1 := by
      rw [generatingMap_apply, ← Q.tsum_rows R]
      exact ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right'
        (Finset.prod_le_one' fun S _ => pow_le_one' (hv1 S) _)
    by_cases hR : R ∉ V₀ ∧ ¬ G.IsProductive R
    · simp only [hv, if_pos hR]
      refine le_min hle1 ?_
      rw [generatingMap_apply, hE, potential_taboo_eq_tsum_mult]
      refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
      obtain ⟨S, hS, hSp⟩ := exists_not_isProductive_of_not_isProductive hR.2 p
      have hm1 : (1 : ℝ≥0∞) ≤ (G.mult R p S : ℝ≥0∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
      by_cases hS0 : S ∈ V₀
      · calc ((G.killedRegion V₀).mult R p).prod (fun S k => v S ^ k) ≤ 1 :=
              Finset.prod_le_one' fun S _ => pow_le_one' (hv1 S) _
          _ ≤ (G.mult R p S : ℝ≥0∞) * (if S ∈ V₀ then w S else E S) := by
              rw [if_pos hS0, hw, Set.indicator_of_mem (show S ∈ {S | ¬ G.IsProductive S} from hSp),
                Pi.one_apply, mul_one]
              exact hm1
          _ ≤ _ := ENNReal.le_tsum (f := fun S => (G.mult R p S : ℝ≥0∞) *
              (if S ∈ V₀ then w S else E S)) S
      · have hSsupp : S ∈ ((G.killedRegion V₀).mult R p).support := by
          rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_neg hS0]
          exact hS
        calc ((G.killedRegion V₀).mult R p).prod (fun S k => v S ^ k) ≤ v S :=
              prod_pow_le_of_mem_support hv1 hSsupp
          _ ≤ E S := by
              simp only [hv, if_pos (⟨hS0, hSp⟩ : S ∉ V₀ ∧ ¬ G.IsProductive S)]
              exact min_le_right _ _
          _ ≤ (G.mult R p S : ℝ≥0∞) * (if S ∈ V₀ then w S else E S) := by
              rw [if_neg hS0]
              exact le_mul_of_one_le_left' hm1
          _ ≤ _ := ENNReal.le_tsum (f := fun S => (G.mult R p S : ℝ≥0∞) *
              (if S ∈ V₀ then w S else E S)) S
    · simp only [hv, if_neg hR]
      exact hle1
  calc G.rowMass Q.rows V₀ T = (G.killedRegion V₀).extinctionVector Q.rows T := by
        rw [rowMass_eq_extinctionVector]
    _ ≤ v T := OrderHom.lfp_le _ hfix T
    _ ≤ E T := by
        simp only [hv, if_pos (⟨hT, hTp⟩ : T ∉ V₀ ∧ ¬ G.IsProductive T)]
        exact min_le_right _ _

open Classical in
/-- **A rule that is not productive leaves at least one non-productive core-rule leaf on
average**: for a law and a set `V₀` whose cut derivations finish from every rule outside `V₀` that
is not productive, every rule that is not productive has at least one expected core-rule leaf that
is not productive. -/
theorem one_le_potential_taboo_of_not_isProductive (Q : G.ProperLaw) (V₀ : Set V)
    (hrm : ∀ T, T ∉ V₀ → ¬ G.IsProductive T → G.rowMass Q.rows V₀ T = 1) {R : V}
    (hR : ¬ G.IsProductive R) :
    1 ≤ ((G.meanMatrix Q.rows).taboo V₀).potential
      (G.meanMatrix Q.rows • V₀.indicator ({S | ¬ G.IsProductive S}.indicator 1)) R := by
  set w : V → ℝ≥0∞ := {S | ¬ G.IsProductive S}.indicator 1 with hw
  set E := ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator w)
    with hE
  have hf : ∀ S, ¬ G.IsProductive S → 1 ≤ (if S ∈ V₀ then w S else E S) := by
    intro S hS
    by_cases hS0 : S ∈ V₀
    · rw [if_pos hS0, hw, Set.indicator_of_mem (show S ∈ {S | ¬ G.IsProductive S} from hS)]
      exact le_rfl
    · rw [if_neg hS0, ← hrm S hS0 hS]
      exact rowMass_le_potential_taboo_of_not_isProductive Q V₀ hS0 hS
  rw [hE, potential_taboo_eq_tsum_mult, ← Q.tsum_rows R]
  refine ENNReal.tsum_le_tsum fun p => le_mul_of_one_le_right' ?_
  obtain ⟨S, hS, hSp⟩ := exists_not_isProductive_of_not_isProductive hR p
  have hm1 : (1 : ℝ≥0∞) ≤ (G.mult R p S : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
  calc (1 : ℝ≥0∞) ≤ (G.mult R p S : ℝ≥0∞) * (if S ∈ V₀ then w S else E S) :=
        one_le_mul_of_one_le_of_one_le hm1 (hf S hSp)
    _ ≤ _ := ENNReal.le_tsum (f := fun S => (G.mult R p S : ℝ≥0∞) *
        (if S ∈ V₀ then w S else E S)) S

/-- **A skeleton that is not productive, seen from a finite core rule set of convergence norm at
most one**: for a law, a finite set `V₀` whose first-entrance mean matrix `M^{V₀}` is irreducible
with convergence norm at most one, and cut derivations finishing from every rule outside `V₀` that
is not productive, a skeleton that is not productive has no productive rule in `V₀`, and the rows
of `M^{V₀}` sum to one. -/
theorem not_isProductive_and_smul_one_eq_of_not_productive (Q : G.ProperLaw) (V₀ : Set V)
    [Finite V₀] (hirr : ((G.meanMatrix Q.rows).firstEntranceKernel V₀).IsIrreducible) {o : V₀}
    (hρ : ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm o ≤ 1)
    (hrm : ∀ T, T ∉ V₀ → ¬ G.IsProductive T → G.rowMass Q.rows V₀ T = 1)
    (hnp : ¬ G.Productive) :
    (∀ R ∈ V₀, ¬ G.IsProductive R) ∧
      ((G.meanMatrix Q.rows).firstEntranceKernel V₀ • fun _ : V₀ => (1 : ℝ≥0∞)) =
        fun _ : V₀ => (1 : ℝ≥0∞) := by
  classical
  set K := G.meanMatrix Q.rows with hK
  set A := K.firstEntranceKernel V₀ with hA
  set w : V → ℝ≥0∞ := {S | ¬ G.IsProductive S}.indicator 1 with hw
  set E := (K.taboo V₀).potential (K • V₀.indicator w) with hE
  set u : V₀ → ℝ≥0∞ := fun j => w j with hu
  have hAu : ∀ R : V₀, (A • u) R = E R := fun R => by
    rw [hE, NonnegKernel.potential_smul, NonnegKernel.green_taboo_mul_smul_indicator_apply]
  have hw1 : ∀ S, w S ≤ 1 := fun S => by
    rw [hw]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) S
  have hle : u ≤ A • u := fun R => by
    rw [hAu]
    by_cases hR : G.IsProductive R
    · simp [hu, hw, hR]
    · simp only [hu, hw, Set.indicator_of_mem (show (R : V) ∈ {S | ¬ G.IsProductive S} from hR)]
      exact one_le_potential_taboo_of_not_isProductive Q V₀ hrm hR
  have hfin : ∀ R, u R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 R)
  -- some rule of `V₀` is not productive
  obtain ⟨R₀, hR₀⟩ : ∃ R, ¬ G.IsProductive R := by
    by_contra h
    push Not at h
    exact hnp h
  obtain ⟨a, ha⟩ : ∃ a : V₀, u a ≠ 0 := by
    by_contra h
    push Not at h
    have hz : V₀.indicator w = 0 := funext fun S => by
      by_cases hS : S ∈ V₀
      · rw [Set.indicator_of_mem hS]
        exact h ⟨S, hS⟩
      · exact Set.indicator_of_notMem hS _
    have hE0 : E R₀ = 0 := by
      rw [hE, hz]
      simp [NonnegKernel.potential, NonnegKernel.smul_apply]
    have h1 := one_le_potential_taboo_of_not_isProductive Q V₀ hrm hR₀
    rw [← hw, ← hK, ← hE, hE0] at h1
    exact absurd h1 (by norm_num)
  have hnz := hirr.ne_zero_of_le_smul hρ hfin hle ha
  have hV : ∀ R ∈ V₀, ¬ G.IsProductive R := by
    intro R hR hRp
    exact hnz ⟨R, hR⟩ (by simp [hu, hw, hRp])
  have hu1 : u = fun _ => 1 := funext fun R => by
    simp only [hu, hw, Set.indicator_of_mem (show (R : V) ∈ {S | ¬ G.IsProductive S} from
      hV R R.2), Pi.one_apply]
  refine ⟨hV, ?_⟩
  rw [← hu1]
  exact hirr.smul_eq_of_le_smul hρ hfin hle

open Classical in
/-- **The potential of the core-rule leaves is positive where the core is reached**: for a strictly
positive law and a set `V₀`, at a rule outside `V₀` that reaches a rule of `V₀`, the expected number
of core-rule leaves of the piece is not zero. -/
theorem potential_taboo_ne_zero_of_transGen {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (V₀ : Set V) {T S : V} (h : Relation.TransGen G.Refs T S) (hS : S ∈ V₀) (hT : T ∉ V₀) :
    ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator 1) T ≠ 0 := by
  set E := ((G.meanMatrix Q.rows).taboo V₀).potential (G.meanMatrix Q.rows • V₀.indicator 1)
    with hE
  have hstep : ∀ {T U : V}, G.Refs T U → (if U ∈ V₀ then (1 : V → ℝ≥0∞) U else E U) ≠ 0 →
      E T ≠ 0 := by
    intro T U ⟨p, hp⟩ hU
    rw [hE, potential_taboo_eq_tsum_mult, ← hE]
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum p))
    refine ENNReal.mul_pos (hpos T p).ne' (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum U)))
    exact ENNReal.mul_pos (by exact_mod_cast hp) hU
  induction h using Relation.TransGen.head_induction_on with
  | single hTS => exact hstep hTS (by simp [hS])
  | head hTU _ ih =>
    rename_i U _
    by_cases hU : U ∈ V₀
    · exact hstep hTU (by simp [hU])
    · exact hstep hTU (by rw [if_neg hU]; exact ih hU)

end CountableSkeleton

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern Unit} {Q : (oneCounter O).ProperLaw}

/-- The references of an interior production at an interior level count its references:
`Σ_S c(S) = deg c_p`. -/
theorem tsum_mult_interiorProd {n : ℕ} (hn : O.nBd ≤ n) (p : O.InteriorProduction ()) :
    ∑' S, ((oneCounter O).mult (n, ()) (O.interiorProd hn p) S : ℝ≥0∞) =
      ((O.interiorMult () p).degree : ℝ≥0∞) := by
  rw [mult_interiorProd, tsum_eq_sum (s := (O.interiorMultAt n p).support) fun S hS => by
    rw [Finsupp.notMem_support_iff.1 hS, Nat.cast_zero]]
  have h := O.sum_interiorMultAt hn p (fun _ => 1)
  simp only [mul_one] at h
  rw [h, Finsupp.degree_apply, Nat.cast_sum]

/-- **A productive pattern at a nondegenerate interior**: at one rule per level, at a strictly
positive law-homogeneous law with an irreducible mean matrix and an interior production with a
number of references other than one, local rate at most one and a dying killed walk make every rule
productive. -/
theorem productive_of_not_isDegenerateInterior (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (hnd : ¬ O.IsDegenerateInterior) {o : ℕ × Unit} (hloc : (oneCounter O).localRate Q.rows o ≤ 1)
    (hK : KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount = 1) :
    (oneCounter O).Productive := by
  classical
  set V₀ : Set (ℕ × Unit) := (O.boundaryRules : Set (ℕ × Unit)) with hV₀
  have hB0 : ((0 : ℕ), ()) ∈ V₀ := by
    rw [hV₀, Finset.mem_coe, mem_boundaryRules]; exact O.one_le_nBd
  have hmem : ∀ T : ℕ × Unit, T ∈ V₀ ↔ T.1 < O.nBd := fun T => by
    rw [hV₀, Finset.mem_coe, mem_boundaryRules]
  have hrm1 : ∀ T, T ∉ V₀ → (oneCounter O).rowMass Q.rows V₀ T = 1 := by
    intro T hT
    obtain ⟨k, rfl⟩ := exists_interiorRule_eq (not_lt.1 fun h => hT ((hmem T).2 h))
    exact le_antisymm (rowMass_le_one Q _ _)
      (by simpa [hK] using extinctionVector_le_rowMass_interiorRule hQ k)
  by_contra hnp
  have hirrA := hirr.firstEntranceKernel V₀
  have hρ := (convergenceNorm_firstEntranceKernel_le_one_iff hirr V₀ ⟨_, hB0⟩ o).2 hloc
  obtain ⟨hV, hA1⟩ := not_isProductive_and_smul_one_eq_of_not_productive Q V₀ hirrA hρ
    (fun T hT _ => hrm1 T hT) hnp
  -- the potential of the core-rule leaves
  set E := (((oneCounter O).meanMatrix Q.rows).taboo V₀).potential
    ((oneCounter O).meanMatrix Q.rows • V₀.indicator 1)
    with hE
  have hind : V₀.indicator ({S | ¬ (oneCounter O).IsProductive S}.indicator (1 : ℕ × Unit → ℝ≥0∞)) =
      V₀.indicator 1 := funext fun S => by
    by_cases hS : S ∈ V₀
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS,
        Set.indicator_of_mem (show S ∈ {S | ¬ (oneCounter O).IsProductive S} from hV S hS)]
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS]
  have hE1 : ∀ R ∈ V₀, E R = 1 := fun R hR => by
    have h := potential_taboo_apply_eq_firstEntranceKernel_smul Q.rows V₀ ⟨R, hR⟩
    simp only at h
    rw [hE, h, hA1]
  have hsplit := fun T => potential_taboo_eq_tsum_mult Q.rows V₀ (1 : ℕ × Unit → ℝ≥0∞) T
  rw [← hE] at hsplit
  set f : ℕ × Unit → ℝ≥0∞ := fun S => if S ∈ V₀ then (1 : ℕ × Unit → ℝ≥0∞) S else E S with hf
  set c : ∀ T, (oneCounter O).Production T → ℝ≥0∞ :=
    fun T p => ∑' S, ((oneCounter O).mult T p S : ℝ≥0∞) * f S with hc
  have hEc : ∀ T, E T = ∑' p, Q.rows T p * c T p := hsplit
  -- every rule that is not productive counts at least one
  have hfnp : ∀ S, ¬ (oneCounter O).IsProductive S → 1 ≤ f S := by
    intro S hS
    by_cases hS0 : S ∈ V₀
    · simp [hf, hS0]
    · have h := one_le_potential_taboo_of_not_isProductive Q V₀
        (fun T hT _ => hrm1 T hT) hS
      rw [hind] at h
      simpa [hf, hS0] using h
  have hc1 : ∀ T p, ¬ (oneCounter O).IsProductive T → 1 ≤ c T p := by
    intro T p hT
    obtain ⟨S, hS, hSp⟩ := exists_not_isProductive_of_not_isProductive hT p
    have hm1 : (1 : ℝ≥0∞) ≤ ((oneCounter O).mult T p S : ℝ≥0∞) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
    exact (one_le_mul_of_one_le_of_one_le hm1 (hfnp S hSp)).trans
      (ENNReal.le_tsum (f := fun S => ((oneCounter O).mult T p S : ℝ≥0∞) * f S) S)
  -- a step from the boundary into the interior
  have hpath := (isIrreducible_meanMatrix_iff hpos).1 hirr ((0 : ℕ), ()) (O.interiorRule 0)
  obtain ⟨R₀, T₀, hR₀, hT₀, p₁, hp₁⟩ := exists_step_leaving_of_transGen hpath hB0
    (by rw [hmem]; simp [interiorRule])
  have hpq : ∀ T (p : (oneCounter O).Production T), Q.rows T p ≠ 0 := fun T p => (hpos T p).ne'
  -- the production `p₁` counts more than one
  have hgt : 1 < c R₀ p₁ := by
    by_cases h0 : ∃ q : O.InteriorProduction (), O.interiorMult () q = 0
    · -- an interior production without references: the interior is productive
      obtain ⟨q, hq⟩ := h0
      have hprod : ∀ T, T ∉ V₀ → (oneCounter O).IsProductive T := by
        rintro ⟨n, ⟨⟩⟩ hT
        have hn : O.nBd ≤ n := not_lt.1 fun h => hT ((hmem _).2 h)
        refine .step (O.interiorProd hn q) fun S hS => absurd ?_ hS
        rw [mult_interiorProd_apply, hq, Finsupp.zero_apply]
      obtain ⟨S₁, hS₁, hS₁p⟩ := exists_not_isProductive_of_not_isProductive (hV R₀ hR₀) p₁
      have hS₁V : S₁ ∈ V₀ := by
        by_contra h
        exact hS₁p (hprod S₁ h)
      have hne : S₁ ≠ T₀ := fun h => hT₀ (h ▸ hS₁V)
      have hET : E T₀ ≠ 0 := potential_taboo_ne_zero_of_transGen hpos V₀
        ((isIrreducible_meanMatrix_iff hpos).1 hirr T₀ ((0 : ℕ), ())) hB0 hT₀
      have hm1 : (1 : ℝ≥0∞) ≤ ((oneCounter O).mult R₀ p₁ S₁ : ℝ≥0∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hS₁
      have hm2 : (1 : ℝ≥0∞) ≤ ((oneCounter O).mult R₀ p₁ T₀ : ℝ≥0∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hp₁
      calc (1 : ℝ≥0∞) < 1 + E T₀ := ENNReal.lt_add_right ENNReal.one_ne_top hET
        _ ≤ ((oneCounter O).mult R₀ p₁ S₁ : ℝ≥0∞) * f S₁ +
            ((oneCounter O).mult R₀ p₁ T₀ : ℝ≥0∞) * f T₀ := by
            simp only [hf, if_pos hS₁V, if_neg hT₀, Pi.one_apply, mul_one]
            exact add_le_add hm1 (le_mul_of_one_le_left' hm2)
        _ = ∑ S ∈ {S₁, T₀}, ((oneCounter O).mult R₀ p₁ S : ℝ≥0∞) * f S :=
            (Finset.sum_pair (f := fun S => ((oneCounter O).mult R₀ p₁ S : ℝ≥0∞) * f S) hne).symm
        _ ≤ c R₀ p₁ := ENNReal.sum_le_tsum _
    · -- every interior production has a reference: no rule is productive
      push Not at h0
      have hall : ∀ T, ¬ (oneCounter O).IsProductive T := by
        intro T hT
        induction hT with
        | @step R p _ ih =>
          by_cases hR : R ∈ V₀
          · exact hV R hR (.step p fun S hS => by
              exact absurd (ih S hS) (by simp))
          · obtain ⟨n, ⟨⟩⟩ := R
            have hn : O.nBd ≤ n := not_lt.1 fun h => hR ((hmem _).2 h)
            have hpe : p = O.interiorProd hn ((O.interiorEquiv hn ()).symm p) :=
              ((O.interiorEquiv hn ()).apply_symm_apply p).symm
            obtain ⟨S, hS, -⟩ := exists_mult_interiorProd_ne_zero
              (fun φ q => by cases φ; exact h0 q) hn ((O.interiorEquiv hn ()).symm p)
            rw [← hpe] at hS
            exact ih S hS
      -- the interior counts more than one
      have hint : ∀ T, T ∉ V₀ → 1 < E T := by
        rintro ⟨n, ⟨⟩⟩ hT
        have hn : O.nBd ≤ n := not_lt.1 fun h => hT ((hmem _).2 h)
        obtain ⟨q, hq⟩ : ∃ q : O.InteriorProduction (), (O.interiorMult () q).degree ≠ 1 := by
          simp only [IsDegenerateInterior, not_forall] at hnd
          obtain ⟨⟨⟩, q, hq⟩ := hnd
          exact ⟨q, hq⟩
        have hcdeg : ∀ q : O.InteriorProduction (),
            ((O.interiorMult () q).degree : ℝ≥0∞) ≤ c (n, ()) (O.interiorProd hn q) := by
          intro q
          rw [← tsum_mult_interiorProd hn q]
          exact ENNReal.tsum_le_tsum fun S =>
            le_mul_of_one_le_right' (hfnp S (hall S))
        rw [hEc]
        refine one_lt_tsum_mul_of_one_le (Q.tsum_rows _) (fun p => hc1 _ p (hall _))
          (hpq _ (O.interiorProd hn q)) ?_
        refine lt_of_lt_of_le ?_ (hcdeg q)
        have h2 : 2 ≤ (O.interiorMult () q).degree := by
          have := Nat.one_le_iff_ne_zero.2 (fun h => h0 q ((Finsupp.degree_eq_zero_iff _).1 h))
          omega
        exact_mod_cast (show 1 < (O.interiorMult () q).degree by omega)
      have hm2 : (1 : ℝ≥0∞) ≤ ((oneCounter O).mult R₀ p₁ T₀ : ℝ≥0∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hp₁
      calc (1 : ℝ≥0∞) < E T₀ := hint T₀ hT₀
        _ ≤ ((oneCounter O).mult R₀ p₁ T₀ : ℝ≥0∞) * f T₀ := by
            simp only [hf, if_neg hT₀]
            exact le_mul_of_one_le_left' hm2
        _ ≤ c R₀ p₁ := ENNReal.le_tsum (f := fun S => ((oneCounter O).mult R₀ p₁ S : ℝ≥0∞) * f S) T₀
  have hlt := one_lt_tsum_mul_of_one_le (Q.tsum_rows R₀) (fun p => hc1 R₀ p (hV R₀ hR₀))
    (hpq R₀ p₁) hgt
  rw [← hEc, hE1 R₀ hR₀] at hlt
  exact lt_irrefl _ hlt

/-- **The finishing criterion at a nondegenerate interior, with no productivity hypothesis**: at one
rule per level, at a strictly positive law-homogeneous law with an irreducible mean matrix and an
interior production with a number of references other than one, the law finishes iff `ρ_loc(o) ≤ 1`
(at any rule `o`) and the killed walk of its interior dies. -/
theorem isFinishing_oneCounter_iff_of_not_isDegenerateInterior (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (hnd : ¬ O.IsDegenerateInterior) (o : ℕ × Unit) :
    (oneCounter O).IsFinishing Q.rows ↔ (oneCounter O).localRate Q.rows o ≤ 1 ∧
      KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount = 1 := by
  constructor
  · intro hfin
    have hG : (oneCounter O).Productive := fun R =>
      isProductive_of_extinctionVector_ne_zero (by rw [congrFun hfin R]; exact one_ne_zero)
    exact (isFinishing_oneCounter_iff hG hpos hQ hirr o).1 hfin
  · rintro ⟨hloc, hK⟩
    exact (isFinishing_oneCounter_iff (productive_of_not_isDegenerateInterior hpos hQ hirr hnd
      hloc hK) hpos hQ hirr o).2 ⟨hloc, hK⟩

/-- **Finishing is `ρ_glob ≤ 1` at a nondegenerate interior, with no productivity hypothesis**: at
one rule per level, at a strictly positive law-homogeneous law with an irreducible mean matrix and
an interior production with a number of references other than one, the law finishes iff
`ρ_glob ≤ 1`, where `ρ_glob = max(ρ_loc, mp_min)`. -/
theorem isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (hnd : ¬ O.IsDegenerateInterior) (o : ℕ × Unit) :
    ((oneCounter O).IsFinishing Q.rows ↔ (oneCounter O).globalRate Q.rows o ≤ 1) ∧
      (oneCounter O).globalRate Q.rows o = max ((oneCounter O).localRate Q.rows o)
        (ENNReal.ofReal (O.interiorMeanMin Q.rows ())) := by
  have hrate := globalRate_oneCounter_eq_max hQ hirr o
  refine ⟨?_, hrate⟩
  rw [isFinishing_oneCounter_iff_of_not_isDegenerateInterior hpos hQ hirr hnd o, hrate,
    max_le_iff, ofReal_interiorMeanMin]
  refine and_congr_right fun _ =>
    KilledBranchingWalk.extinctionVector_eq_one_iff (sum_interiorWeight Q) ?_ ?_
  · simp only [IsDegenerateInterior, not_forall] at hnd
    obtain ⟨⟨⟩, p, hp⟩ := hnd
    refine ⟨p, interiorWeight_ne_zero hpos p, ?_⟩
    rw [Finsupp.degree_apply] at hp
    rw [interiorCount, Finsupp.sum_mapDomain_index_inj fst_injective_unit]
    exact hp
  · obtain ⟨u, hu, hau⟩ := exists_interiorStep_pos_of_isIrreducible hQ hirr
    exact Or.inl ⟨u, hu, hau⟩

end OneCounterPattern

end PricedGrammars

end
