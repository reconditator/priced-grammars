/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ComputablePricingAtOneRule
import PricedGrammars.Countable.ConductanceSeriesBracket
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.HeldValueLimit
import PricedGrammars.Countable.RuleTruncation
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The rule-truncation limit from strict certificates, and solved charges of non-computable value

Fix an indexing `e` of the rules with finitely many rules at every level and below. The rule
truncation at level `N` holds every rule of index above `N` at `∞`; the limit of its least fixed
points as `N` grows is the rule-truncation limit `z`. A rule where `z` is finite lies in a finite
piece of the grammar (its rules of index at most some `N`, the productions leaving the piece
priced at `∞`) that prices it finitely.

Under the positive rule floor, `z` is read from strict certificates: vectors named by finitely many
fraction codes, `∞` elsewhere, at which the charged operator lies strictly below the vector at every
rule the codes name. Every such vector lies above `z`, and they come as close to `z` as wished at
every rule, the value `∞` included. So `z` does not depend on the indexing, and on a computable
presentation with computable rows, under the floor at every grammar of the family, it is upper
semicomputable, uniformly in the parameter and the rule. Since `z` is a fixed point lying above the
least fixed point, on such a presentation, where `z` is finite at every rule, a solved charge whose
value at a rule is not computable is not the only solved charge. Read the other way: a unique solved
charge with a value that is not computable has a rule that every finite piece prices at `∞`.

## Main definitions

* `CountableSkeleton.codeListVector`: the vector a finite list of pairs of a rule and a fraction
  code names, `∞` at the rules the list does not name.

## Main results

* `CountableSkeleton.chargedPhiAtShares_smul_le_smul`: `Φ_m(a • x) ≤ a • Φ_m(x)` for a finite
  `a ≥ 1`; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_smul_apply_lt`: under the positive rule floor, at a rule
  where `x` is fixed and finite, `Φ_m(a • x) < a · x` there for every finite `a > 1`.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_lt_iff` and
  `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_iInf_codeListVector`: under the positive
  rule floor, with finitely many rules at every level and below, the rule-truncation limit at a
  rule is the infimum over strict certificates of their value there.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_of_finite`: under the positive rule floor,
  the rule-truncation limit is the same for any two such indexings.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_chargedLfp`: on finitely many rules the
  rule-truncation limit is the least fixed point; no other hypothesis.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_ne_top_of_isProductive`: at unnormalised
  shares the rule-truncation limit is finite at every productive rule.
* `CountableSkeleton.ComputablePresentation.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top`:
  on a computable presentation with computable rows, under the positive rule floor at every
  grammar of the family, the rule-truncation limit is upper semicomputable jointly in the
  parameter and the rule, the value `∞` included; the indexing need not be computable.
* `ComputablePresentation.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top`: on a
  computable presentation with computable rows, under the positive rule floor at `G a`, where the
  rule-truncation limit of `G a` is finite at every rule, a solved charge whose value at `R` is not
  computable has a second solved charge differing from it at `R`.
* `exists_iInf_lfp_layerPhiAtShares_top_eq_top_of_existsUnique_of_not_isComputable`: on a computable
  presentation with computable rows, under the positive rule floor at `G a`, a unique solved charge
  whose value at `R` is not computable leaves the rule-truncation limit infinite at some rule.

## Modeling decisions

* The rule truncation at level `N` is the layer operator `CountableSkeleton.layerPhiAtShares`
  over the rules `{S | N < e S}` held at `∞`; its limit is written out as the infimum over `N` of
  the least fixed points, as in `PricedGrammars.Countable.RuleTruncation`, where it is shown a
  fixed point lying between the least and the greatest fixed points.
* The indexing `e` is any map to `ℕ` with finitely many rules at every level and below
  (`Encodable.encode` is one); it enters no computation, so it need not be computable.
* A certificate is a list of pairs of a rule and a `FracCode`; where a rule appears twice the first
  pair counts. Strictness is what makes a certificate checkable in finitely many steps on a
  computable presentation (finitely many productions per rule, rational entries).
* "Computable at a rule" is `ENNReal.IsComputable` of the value over `Unit`, as in
  `PricedGrammars.Countable.ComputablePricingSupersolution`.

## Scope

* The positive rule floor is assumed for the certificates. Without it the reading of the limit by
  certificates is not treated here.
* The test is one-sided: where the rule-truncation limit is infinite at some rule nothing is
  claimed. Whether a unique solved charge with a value that is not computable exists is not
  treated here.
* Which solved charge is the second one is not stated.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace PricedGrammars

namespace CountableSkeleton

section Certificates

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The vector a list of pairs of a rule and a fraction code names: at a rule, the point named by
the code of the first pair of the list at that rule, and `∞` at a rule no pair of the list names. -/
def codeListVector [DecidableEq V] (c : List (V × FracCode)) : V → ℝ≥0∞ :=
  fun S ↦ ENNReal.ofFracCode ((c.lookup S).getD none)

/-- The vector a list of codes names is `∞` at a rule no pair of the list names. -/
theorem codeListVector_eq_top [DecidableEq V] {c : List (V × FracCode)} {S : V}
    (h : ∀ s ∈ c, s.1 ≠ S) : codeListVector c S = ⊤ := by
  have : c.lookup S = none :=
    List.lookup_eq_none_iff.2 fun s hs ↦ by rw [bne_iff_ne]; exact (h s hs).symm
  change ENNReal.ofFracCode ((c.lookup S).getD none) = ⊤
  rw [this]
  rfl

/-- Where the vector a list of codes names is finite, some pair of the list names the rule. -/
theorem exists_mem_of_codeListVector_ne_top [DecidableEq V] {c : List (V × FracCode)} {S : V}
    (h : codeListVector c S ≠ ⊤) : ∃ s ∈ c, s.1 = S := by
  by_contra h'
  push Not at h'
  exact h (codeListVector_eq_top h')

/-- **The charged operator grows at most linearly under scaling**: for a finite `a ≥ 1`,
`Φ_m(a • x) ≤ a • Φ_m(x)`; no hypothesis on the charge or the shares. -/
theorem chargedPhiAtShares_smul_le_smul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {a : ℝ≥0∞} (ha : 1 ≤ a) (ha' : a ≠ ⊤) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m (a • x) ≤ a • G.chargedPhiAtShares γ m x := by
  intro R
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hpc : ∀ p : G.Production R, G.prodCharge γ (a • x) p ≤ a * G.prodCharge γ x p := by
    intro p
    simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    exact add_le_add (le_mul_of_one_le_left (by positivity) ha)
      (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _))
  have hsum : a⁻¹ * ∑' p, m R p / G.prodCharge γ x p ≤
      ∑' p, m R p / G.prodCharge γ (a • x) p := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p ↦ ?_
    calc a⁻¹ * (m R p / G.prodCharge γ x p) = m R p / (a * G.prodCharge γ x p) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl ha')]
          ring
      _ ≤ _ := ENNReal.div_le_div_left (hpc p) _
  simp only [Pi.smul_apply, smul_eq_mul, chargedPhiAtShares_apply]
  calc _ ≤ (a⁻¹ * ∑' p, m R p / G.prodCharge γ x p)⁻¹ := ENNReal.inv_le_inv.mpr hsum
    _ = _ := by
      rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 ha')) (Or.inl (ENNReal.inv_ne_top.2 ha0)),
        inv_inv]

/-- **A scaled fixed point is a strict supersolution at a finite rule**: under the positive rule
floor, at a rule where `Φ_m(x) = x` and `x` is finite, for every finite `a > 1`,
`Φ_m(a • x) < a · x` there. -/
theorem chargedPhiAtShares_smul_apply_lt (hRF : G.HasPositiveRuleFloor γ m) {x : V → ℝ≥0∞}
    {R : V} (hx : G.chargedPhiAtShares γ m x R = x R) (hxR : x R ≠ ⊤) {a : ℝ≥0∞} (ha : 1 < a)
    (ha' : a ≠ ⊤) : G.chargedPhiAtShares γ m (a • x) R < a * x R := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
  set T := ∑' p, m R p / G.prodCharge γ x p with hT
  have hxT : x R = T⁻¹ := by rw [← hx, chargedPhiAtShares_apply]
  have hx0 : x R ≠ 0 := (hx ▸ chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF x R).ne'
  have hTtop : T ≠ ⊤ := fun h ↦ hx0 (by rw [hxT, h, ENNReal.inv_top])
  have hT0 : T ≠ 0 := fun h ↦ hxR (by rw [hxT, h, ENNReal.inv_zero])
  obtain ⟨p, hp⟩ : ∃ p, m R p / G.prodCharge γ x p ≠ 0 := by
    by_contra h
    push Not at h
    exact hT0 (ENNReal.tsum_eq_zero.2 h)
  have hpT : m R p / G.prodCharge γ x p ≠ ⊤ :=
    ne_top_of_le_ne_top hTtop (ENNReal.le_tsum (f := fun p ↦ m R p / G.prodCharge γ x p) p)
  have hm0 : m R p ≠ 0 := fun h ↦ hp (by rw [h, ENNReal.zero_div])
  have hpc : G.prodCharge γ x p ≠ ⊤ := fun h ↦ hp (by rw [h, ENNReal.div_top])
  have hmtop : m R p ≠ ⊤ := fun h ↦ hpT (by rw [h, ENNReal.top_div_of_ne_top hpc])
  have hγ0 : (γ R p : ℝ≥0∞) ≠ 0 := by
    intro h
    refine hRF R (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_)
    refine le_trans ?_ (ENNReal.le_tsum (f := fun p ↦ m R p / (γ R p : ℝ≥0∞)) p)
    simp [h, ENNReal.div_zero hm0]
  set s := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S with hs
  have hpcx : G.prodCharge γ x p = γ R p + s := rfl
  have hstop : s ≠ ⊤ := fun h ↦ hpc (by rw [hpcx, h, add_top])
  have hpca : G.prodCharge γ (a • x) p = γ R p + a * s := by
    simp only [prodCharge, Pi.smul_apply, smul_eq_mul, hs, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
  have hlt : G.prodCharge γ (a • x) p < a * G.prodCharge γ x p := by
    rw [hpca, hpcx, mul_add]
    refine ENNReal.add_lt_add_right (ENNReal.mul_ne_top ha' hstop) ?_
    calc (γ R p : ℝ≥0∞) = 1 * γ R p := (one_mul _).symm
      _ < a * γ R p := ENNReal.mul_lt_mul_left hγ0 ENNReal.coe_ne_top ha
  have hpc' : ∀ q : G.Production R, G.prodCharge γ (a • x) q ≤ a * G.prodCharge γ x q := by
    intro q
    simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    exact add_le_add (le_mul_of_one_le_left (by positivity) ha.le)
      (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _))
  have hdiv : ∀ q : G.Production R,
      m R q / (a * G.prodCharge γ x q) = a⁻¹ * (m R q / G.prodCharge γ x q) := by
    intro q
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl ha')]
    ring
  have hsum : a⁻¹ * T < ∑' q, m R q / G.prodCharge γ (a • x) q := by
    rw [hT, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_lt_tsum (i := p) ?_ (fun q ↦ ?_) ?_
    · rw [ENNReal.tsum_mul_left, ← hT]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0) hTtop
    · rw [← hdiv]
      exact ENNReal.div_le_div_left (hpc' q) _
    · rw [← hdiv]
      exact ENNReal.div_lt_div_left hm0 hmtop hlt
  rw [chargedPhiAtShares_apply, hxT]
  calc _ < (a⁻¹ * T)⁻¹ := ENNReal.inv_lt_inv.2 hsum
    _ = _ := by
      rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 ha')) (Or.inl (ENNReal.inv_ne_top.2 ha0)),
        inv_inv]

/-- **A list of codes that is a supersolution where it is finite lies above a rule truncation**:
if every rule a list of codes names has index at most `N` and the charged operator at the
vector it names is at most that vector at those rules, the least fixed point of the rule
truncation at level `N` lies below that vector. -/
theorem lfp_layerPhiAtShares_top_le_codeListVector [DecidableEq V] (e : V → ℕ) {N : ℕ}
    {c : List (V × FracCode)} (hN : ∀ s ∈ c, e s.1 ≤ N)
    (hc : ∀ s ∈ c, G.chargedPhiAtShares γ m (codeListVector c) s.1 ≤ codeListVector c s.1) :
    OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) ≤ codeListVector c := by
  have htop : ∀ S, N < e S → codeListVector c S = ⊤ := fun S hS ↦
    codeListVector_eq_top fun s hs h ↦ (h ▸ hS).not_ge (hN s hs)
  have hpw : ∀ inst : ∀ j, Decidable (j ∈ {R | N < e R}),
      @Set.piecewise _ _ {R | N < e R} (fun _ ↦ ⊤) (codeListVector c) inst =
        codeListVector c := by
    intro inst
    funext S
    by_cases hS : S ∈ {R | N < e R}
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, htop S hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  refine OrderHom.lfp_le _ fun S ↦ ?_
  rw [layerPhiAtShares_apply, hpw]
  by_cases hS : S ∈ {R | N < e R}
  · rw [Set.piecewise, if_pos hS, htop S hS]
  · rw [Set.piecewise, if_neg hS]
    by_cases hy : codeListVector c S = ⊤
    · rw [hy]
      exact le_top
    · obtain ⟨s, hs, rfl⟩ := exists_mem_of_codeListVector_ne_top hy
      exact hc s hs

/-- **Strict certificates come as close as wished to a rule truncation from above**: under the
positive rule floor, with finitely many rules at every level and below, wherever the least fixed
point of the rule truncation at level `N` lies below `b` at `R`, some list of codes names a vector
that is a strict supersolution at every rule it names and lies below `b` at `R`. -/
theorem exists_codeListVector_lt [DecidableEq V] (hRF : G.HasPositiveRuleFloor γ m)
    {e : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite) (N : ℕ) {R : V} {b : ℝ≥0∞}
    (hb : OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) R < b) :
    ∃ c : List (V × FracCode),
      (∀ s ∈ c, G.chargedPhiAtShares γ m (codeListVector c) s.1 < codeListVector c s.1) ∧
        codeListVector c R < b := by
  have hLtop' : ∀ S, N < e S →
      OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) S = ⊤ := fun S hS ↦
    lfp_layerPhiAtShares_const_apply_of_mem γ m (fun _ ↦ ⊤) hS
  have hfix' := OrderHom.map_lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)
  generalize OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) = L at hb hLtop' hfix'
  have hpwL : ∀ inst : ∀ j, Decidable (j ∈ {S | N < e S}),
      @Set.piecewise _ _ {S | N < e S} (fun _ ↦ ⊤) L inst = L := by
    intro inst
    funext S
    by_cases hS : S ∈ {S | N < e S}
    · rw [Set.piecewise, if_pos hS, hLtop' S hS]
    · rw [Set.piecewise, if_neg hS]
  have hfix : ∀ S, e S ≤ N → G.chargedPhiAtShares γ m L S = L S := by
    intro S hS
    have h := congrFun hfix' S
    rw [layerPhiAtShares_apply, Set.piecewise,
      if_neg (show S ∉ {S | N < e S} from not_lt.2 hS), hpwL] at h
    exact h
  -- the rules where the truncation is finite
  have hKfin : {S | e S ≤ N ∧ L S ≠ ⊤}.Finite := (he N).subset fun _ hS ↦ hS.1
  set K := hKfin.toFinset with hK
  have hmemK : ∀ {S}, S ∈ K ↔ e S ≤ N ∧ L S ≠ ⊤ := by
    intro S
    rw [hK, Set.Finite.mem_toFinset]
    rfl
  have hoffK : ∀ S, S ∉ K → L S = ⊤ := by
    intro S hS
    by_contra h
    by_cases he' : e S ≤ N
    · exact hS (hmemK.2 ⟨he', h⟩)
    · exact h (hLtop' S (not_le.1 he'))
  have hLR : L R ≠ ⊤ := hb.ne_top
  have hRK : R ∈ K := by
    by_contra h
    exact hLR (hoffK R h)
  have hpos : ∀ S ∈ K, L S ≠ 0 := fun S hS ↦
    ((hfix S (hmemK.1 hS).1) ▸ chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF L S).ne'
  -- a first scale `t > 1` keeping `t · L(R) < b`
  have hcont : ∀ u : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * L R) (𝓝 u) (𝓝 (u * L R)) :=
    fun u ↦ ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto u) (Or.inr hLR)
  obtain ⟨t, htR, ht1⟩ :=
    ((((by simpa using hcont 1) : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * L R) (𝓝 1)
      (𝓝 (L R))).eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ≥0)))).exists
  have ht1' : (1 : ℝ≥0∞) < t := by exact_mod_cast ht1
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have hmargin : ∀ S ∈ K, G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • L) S < t * L S :=
    fun S hS ↦ chargedPhiAtShares_smul_apply_lt hRF (hfix S (hmemK.1 hS).1) (hmemK.1 hS).2 ht1'
      ENNReal.coe_ne_top
  -- a second scale `t' > t` keeping the margin and `t' · L(R) < b`
  have hev : ∀ S ∈ K, ∀ᶠ u : ℝ≥0 in 𝓝 t,
      ((u / t : ℝ≥0) : ℝ≥0∞) * G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • L) S < t * L S := by
    intro S hS
    have hlim : Tendsto (fun u : ℝ≥0 ↦ ((u / t : ℝ≥0) : ℝ≥0∞) *
        G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • L) S) (𝓝 t)
        (𝓝 (((t / t : ℝ≥0) : ℝ≥0∞) * G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • L) S)) :=
      ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto _ |>.comp
        ((continuous_id.div_const t).tendsto t)) (Or.inr (hmargin S hS).ne_top)
    rw [div_self ht0, ENNReal.coe_one, one_mul] at hlim
    exact hlim.eventually (gt_mem_nhds (hmargin S hS))
  obtain ⟨u, ⟨hu, huR⟩, htu⟩ :=
    (((Filter.eventually_all_finset K).2 hev).and ((hcont t).eventually (gt_mem_nhds htR))
      |>.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi t))).exists
  have htu' : t < u := htu
  -- a rational value between `t · L` and `u · L` at every rule of `K`
  have hch : ∀ S ∈ K, ∃ q : ℕ × ℕ, (t : ℝ≥0∞) * L S < ENNReal.ofFracCode (some q) ∧
      ENNReal.ofFracCode (some q) < u * L S := fun S hS ↦
    ENNReal.exists_ofFracCode_some_btwn
      (ENNReal.mul_lt_mul_left (hpos S hS) (hmemK.1 hS).2 (by exact_mod_cast htu'))
  choose! f hf using hch
  refine ⟨K.toList.map fun S ↦ (S, (some (f S) : FracCode)), ?_⟩
  set c := K.toList.map fun S ↦ (S, (some (f S) : FracCode)) with hc
  have hin : ∀ S ∈ K, codeListVector c S = ENNReal.ofFracCode (some (f S)) := by
    intro S hS
    simp only [codeListVector, hc]
    rw [List.lookup_graph (fun S ↦ (some (f S) : FracCode)) (Finset.mem_toList.2 hS)]
    rfl
  have hkeys : ∀ s ∈ c, s.1 ∈ K := by
    intro s hs
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hs
    exact Finset.mem_toList.1 hS
  have hout : ∀ S, S ∉ K → codeListVector c S = ⊤ := fun S hS ↦
    codeListVector_eq_top fun s hs h ↦ hS (h ▸ hkeys s hs)
  have hle : codeListVector c ≤ (u : ℝ≥0∞) • L := by
    intro S
    by_cases hS : S ∈ K
    · rw [hin S hS, Pi.smul_apply, smul_eq_mul]
      exact (hf S hS).2.le
    · rw [hout S hS, Pi.smul_apply, hoffK S hS, smul_eq_mul,
        ENNReal.mul_top (by exact_mod_cast (ht0.bot_lt.trans htu').ne')]
  have hsmul : ((u / t : ℝ≥0) : ℝ≥0∞) • ((t : ℝ≥0∞) • L) = (u : ℝ≥0∞) • L := by
    rw [smul_smul, ← ENNReal.coe_mul, div_mul_cancel₀ u ht0]
  have hut : (1 : ℝ≥0∞) ≤ ((u / t : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (one_le_div (pos_iff_ne_zero.2 ht0)).2 htu'.le
  have hstrict : ∀ S ∈ K,
      G.chargedPhiAtShares γ m (codeListVector c) S < codeListVector c S := by
    intro S hS
    calc G.chargedPhiAtShares γ m (codeListVector c) S
        ≤ G.chargedPhiAtShares γ m ((u : ℝ≥0∞) • L) S := (G.chargedPhiAtShares γ m).monotone hle S
      _ = G.chargedPhiAtShares γ m (((u / t : ℝ≥0) : ℝ≥0∞) • ((t : ℝ≥0∞) • L)) S := by
          rw [hsmul]
      _ ≤ ((u / t : ℝ≥0) : ℝ≥0∞) * G.chargedPhiAtShares γ m ((t : ℝ≥0∞) • L) S :=
          chargedPhiAtShares_smul_le_smul γ m hut ENNReal.coe_ne_top _ S
      _ < t * L S := hu S hS
      _ < codeListVector c S := by rw [hin S hS]; exact (hf S hS).1
  refine ⟨fun s hs ↦ hstrict s.1 (hkeys s hs), ?_⟩
  rw [hin R hRK]
  exact (hf R hRK).2.trans huR

/-- **The rule-truncation limit read from strict certificates**: under the positive rule floor,
with finitely many rules of index at most every `N`, the limit of the rule truncations lies below
`b` at `R` exactly when some list of codes names a vector that is a strict supersolution at every
rule it names and lies below `b` at `R`. -/
theorem iInf_lfp_layerPhiAtShares_top_lt_iff [DecidableEq V] (hRF : G.HasPositiveRuleFloor γ m)
    {e : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite) (R : V) (b : ℝ≥0∞) :
    (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)) R < b ↔
      ∃ c : List (V × FracCode),
        (∀ s ∈ c, G.chargedPhiAtShares γ m (codeListVector c) s.1 < codeListVector c s.1) ∧
          codeListVector c R < b := by
  constructor
  · intro h
    rw [iInf_apply, iInf_lt_iff] at h
    obtain ⟨N, hN⟩ := h
    exact exists_codeListVector_lt hRF he N hN
  · rintro ⟨c, hc, hcR⟩
    have hN : ∀ s ∈ c, e s.1 ≤ (c.map fun s ↦ e s.1).sum := fun s hs ↦
      List.le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)
    refine lt_of_le_of_lt ?_ hcR
    rw [iInf_apply]
    exact iInf_le_of_le _ (lfp_layerPhiAtShares_top_le_codeListVector e hN
      (fun s hs ↦ (hc s hs).le) R)

/-- **The rule-truncation limit is the infimum over strict certificates**: under the positive
rule floor, with finitely many rules of index at most every `N`, the limit of the rule
truncations at `R` is the infimum, over the lists of codes naming a vector that is a strict
supersolution at every rule it names, of that vector at `R`; the value `∞` included, where no
such list names `R`. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_iInf_codeListVector [DecidableEq V]
    (hRF : G.HasPositiveRuleFloor γ m) {e : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite) (R : V) :
    (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)) R =
      ⨅ (c : List (V × FracCode))
        (_ : ∀ s ∈ c, G.chargedPhiAtShares γ m (codeListVector c) s.1 < codeListVector c s.1),
        codeListVector c R := by
  refine le_antisymm (le_iInf₂ fun c hc ↦ le_of_forall_gt fun b hb ↦
    (iInf_lfp_layerPhiAtShares_top_lt_iff hRF he R b).2 ⟨c, hc, hb⟩) ?_
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨c, hc, hcR⟩ := (iInf_lfp_layerPhiAtShares_top_lt_iff hRF he R b).1 hb
  exact (iInf₂_le c hc).trans_lt hcR

/-- **The rule-truncation limit does not depend on the indexing**: under the positive rule floor,
two indexings of the rules, each with finitely many rules at most every level, give the same
limit of the rule truncations. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_of_finite (hRF : G.HasPositiveRuleFloor γ m)
    {e e' : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite) (he' : ∀ N, {S | e' S ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) =
      ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e' S} fun _ ↦ ⊤) := by
  classical
  funext R
  rw [iInf_lfp_layerPhiAtShares_top_eq_iInf_codeListVector hRF he,
    iInf_lfp_layerPhiAtShares_top_eq_iInf_codeListVector hRF he']

/-- **On finitely many rules the rule-truncation limit is the least fixed point**: with finitely
many rules, for every indexing, the limit of the rule truncations is `Γ̄_m`; no other
hypothesis. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_chargedLfp [Finite V]
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (e : V → ℕ) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) = G.chargedLfp γ m := by
  obtain ⟨N, hN⟩ := (Set.finite_range e).bddAbove
  refine le_antisymm (iInf_le_of_le N ?_)
    (le_iInf fun _ ↦ chargedLfp_le_lfp_layerPhiAtShares_top γ m _)
  have hempty : {S | N < e S} = ∅ :=
    Set.eq_empty_of_forall_notMem fun S hS ↦ (not_lt.2 (hN ⟨S, rfl⟩)) hS
  refine OrderHom.lfp_le _ (le_of_eq ?_)
  funext S
  rw [layerPhiAtShares_apply, hempty, Set.piecewise_empty, Set.piecewise_empty]
  exact congrFun (OrderHom.map_lfp (G.chargedPhiAtShares γ m)) S

/-- **A productive rule has a finite rule-truncation limit**: at unnormalised shares, for every
indexing, the limit of the rule truncations is finite at every productive rule; no floor and no
other hypothesis. -/
theorem iInf_lfp_layerPhiAtShares_top_ne_top_of_isProductive (γ : ∀ R, G.Production R → ℝ≥0)
    (hm : G.IsUnnormalizedShares m) (e : V → ℕ) {R : V} (hR : G.IsProductive R) :
    (⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤)) R ≠ ⊤ :=
  ne_top_of_le_ne_top (structuralBound_lt_top γ hm hR).ne
    ((iInf_lfp_layerPhiAtShares_top_le_gfp γ m e).trans (gfp_le_structuralBound γ hm) R)

end Certificates

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

open Computable in
/-- **The rule-truncation limit is upper semicomputable**, uniformly in the parameter and the
rule, the value `∞` included: on a computable presentation, at a charge and shares that are
computable rows, under the positive rule floor at every skeleton of the family, for every
indexing of the rules with finitely many rules at most every level. The indexing need not be
computable. By the search over strict certificates named by finite lists of fraction codes. -/
theorem isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) {e : V → ℕ}
    (he : ∀ N, {S | e S ≤ N}.Finite) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (⨅ N, OrderHom.lfp
        ((G q.1).layerPhiAtShares (γ q.1) (m q.1) {S | N < e S} fun _ ↦ ⊤)) q.2 := by
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm'⟩ := hm
  have hγ₁ : (P.comp (f := Prod.fst) (β := α × List (V × FracCode)) fst).IsComputableRow
      fun b R p ↦ (γ b.1 R p : ℝ≥0∞) :=
    ⟨fun b q ↦ cγ b.1 q, hcγ.comp (fst.comp fst) snd, fun b R p ↦ hγ' b.1 R p⟩
  have hm₁ : (P.comp (f := Prod.fst) (β := α × List (V × FracCode)) fst).IsComputableRow
      fun b ↦ m b.1 :=
    ⟨fun b q ↦ cm b.1 q, hcm.comp (fst.comp fst) snd, fun b R p ↦ hm' b.1 R p⟩
  obtain ⟨cΦ, hcΦ, hΦ⟩ := exists_computable_iterate
    (P.comp (f := Prod.fst) (β := α × List (V × FracCode)) fst) hγ₁ hm₁
    (x₀ := fun b ↦ codeListVector b.2)
    (c₀ := fun b S ↦ (b.2.lookup S).getD none)
    (option_getD (listLookup.comp snd (snd.comp fst)) (const none)).to₂ fun _ _ ↦ rfl
  let test : α → List (V × FracCode) → Bool := fun a c ↦
    c.all fun s ↦ FracCode.blt (cΦ (a, c) (1, s.1)) ((c.lookup s.1).getD none)
  have htest : ∀ a c, test a c = true ↔ ∀ s ∈ c,
      (G a).chargedPhiAtShares (γ a) (m a) (codeListVector c) s.1 < codeListVector c s.1 := by
    intro a c
    simp only [test, List.all_eq_true, FracCode.blt_iff, hΦ, Function.iterate_one]
    rfl
  have htestc : Computable₂ test := by
    refine list_all snd ?_
    exact (FracCode.primrec₂_blt.to_comp.comp
      (hcΦ.comp fst ((const 1).pair (fst.comp snd)))
      (option_getD (listLookup.comp (fst.comp snd) (snd.comp fst)) (const none))).to₂
  rw [ENNReal.isUpperSemicomputable_iff_rePred]
  refine rePred_iff_exists_computable₂.2 ⟨fun p n ↦
    (test p.1.1 ((Encodable.decode n).getD []) &&
      FracCode.blt ((((Encodable.decode n).getD []).lookup p.1.2).getD none) (some p.2)),
    ?_, fun p ↦ ?_⟩
  · have hdec : Computable fun x : ((α × V) × ℕ × ℕ) × ℕ ↦
        ((Encodable.decode (α := List (V × FracCode)) x.2).getD []) :=
      option_getD (Computable.decode.comp snd) (const [])
    exact (Primrec.and.to_comp.comp (htestc.comp (fst.comp (fst.comp fst)) hdec)
      (FracCode.primrec₂_blt.to_comp.comp
        (option_getD (listLookup.comp (snd.comp (fst.comp fst)) hdec) (const none))
        (option_some.comp (snd.comp fst)))).to₂
  · rw [iInf_lfp_layerPhiAtShares_top_lt_iff (hRF p.1.1) he]
    constructor
    · rintro ⟨c, hc, hcR⟩
      refine ⟨Encodable.encode c, ?_⟩
      dsimp only
      rw [Encodable.encodek, Option.getD_some, Bool.and_eq_true, htest, FracCode.blt_iff]
      exact ⟨hc, hcR⟩
    · rintro ⟨n, hn⟩
      dsimp only at hn
      rw [Bool.and_eq_true, htest, FracCode.blt_iff] at hn
      exact ⟨_, hn.1, hn.2⟩

open Computable in
/-- **The rule-truncation limit at one grammar and one rule is upper semicomputable**, the value `∞`
included, on a computable presentation with computable rows, for an indexing with finitely many
rules at every level and below, under the positive rule floor at that grammar alone. -/
theorem isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top_apply (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {e : V → ℕ}
    (he : ∀ N, {S | e S ≤ N}.Finite) (R : V) :
    ENNReal.IsUpperSemicomputable fun _ : Unit ↦
      (⨅ N, OrderHom.lfp ((G a).layerPhiAtShares (γ a) (m a) {S | N < e S} fun _ ↦ ⊤)) R := by
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm'⟩ := hm
  have h := isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top
    (P.comp (f := fun _ : Unit ↦ a) (const a))
    ⟨fun _ q ↦ cγ a q, hcγ.comp (const a) snd, fun _ R p ↦ hγ' a R p⟩
    ⟨fun _ q ↦ cm a q, hcm.comp (const a) snd, fun _ R p ↦ hm' a R p⟩ (fun _ ↦ hRF) he
  exact h.comp (const ((), R))

/-- **A solved charge not computable at a rule is not the only one, wherever finite pieces price
finitely**: on a computable presentation, at a charge and shares that are computable rows, under the
positive rule floor at `G a`, if the limit of the rule truncations of `G a` (for an indexing with
finitely many rules at every level and below) is finite at every rule, a solved charge whose value
at `R` is not computable has a second solved charge differing from it at `R`. -/
theorem exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {e : V → ℕ}
    (he : ∀ N, {S | e S ≤ N}.Finite)
    (hfin : ∀ S,
      (⨅ N, OrderHom.lfp ((G a).layerPhiAtShares (γ a) (m a) {S | N < e S} fun _ ↦ ⊤)) S ≠ ⊤)
    {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R := by
  have hlfp := isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hx
  have hle : (G a).chargedLfp (γ a) (m a) ≤
      ⨅ N, OrderHom.lfp ((G a).layerPhiAtShares (γ a) (m a) {S | N < e S} fun _ ↦ ⊤) :=
    le_iInf fun _ ↦ chargedLfp_le_lfp_layerPhiAtShares_top (γ a) (m a) _
  have hlim : (G a).IsSolvedCharge (γ a) (m a)
      (⨅ N, OrderHom.lfp ((G a).layerPhiAtShares (γ a) (m a) {S | N < e S} fun _ ↦ ⊤)) :=
    ⟨fun S ↦ (hlfp.pos S).trans_le (hle S), hfin,
      chargedPhiAtShares_iInf_lfp_layerPhiAtShares_top (γ a) (m a) e⟩
  by_contra hne
  push Not at hne
  have hl := hne _ hlfp
  have hg := hne _ hlim
  refine hR ⟨hl ▸ P.isLowerSemicomputable_chargedLfp_apply hγ hm a hRF R, ?_⟩
  rw [← hg]
  exact P.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top_apply hγ hm a hRF he R

/-- **A unique solved charge not computable at a rule has a rule that every finite piece prices at
`∞`**: on a computable presentation with computable rows, under the positive rule floor at `G a` and
for an indexing with finitely many rules at every level and below, if the solved charge of `G a` is
unique and its value at `R` is not computable, the limit of the rule truncations of `G a` is
infinite at some rule. -/
theorem exists_iInf_lfp_layerPhiAtShares_top_eq_top_of_existsUnique_of_not_isComputable
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {e : V → ℕ}
    (he : ∀ N, {S | e S ≤ N}.Finite) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R)
    (hu : ∃! y, (G a).IsSolvedCharge (γ a) (m a) y) :
    ∃ S, (⨅ N, OrderHom.lfp ((G a).layerPhiAtShares (γ a) (m a) {S | N < e S} fun _ ↦ ⊤)) S =
      ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyR⟩ := P.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top
    hγ hm a hRF he h hx R hR
  exact hyR (congrFun (hu.unique hy hx) R)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
