/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FixedPointConditionedLawOn
public import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.Finishing

/-!
# The conditioned law of a weight table at a fixed point of its tree system

Let `ω` be a weight table on a countable skeleton (any value in `[0, ∞]` on every production) and
`fx` a fixed point of its tree system `T_ω`, finite at every rule. At a rule `R` with `fx(R) > 0`
the rows conditioned by `fx`, `ω(p)·Π_S fx(S)^{c_p(S)}/fx(R)`
(`CountableSkeleton.fixedPointDualRows`), sum to one, and a production referencing a rule with `fx =
0` gets zero. So these rows are a law on the system of `A = {R | fx(R) > 0}`
(`CountableSkeleton.componentSkeleton`): the *conditioned law of the table at `fx`*. Read on that
system the table is the *cut table*, `ω(p)` on a production whose references all lie in `A` and zero
on one that leaves `A`; a finished derivation from `R` has mass `Π_{u∈τ} ω_A(p_u)/fx(R)` under the
conditioned law, these masses sum to `Z_{ω_A}(R)/fx(R) ≤ 1`, and at the least solution `fx = Z_ω`
the tree total of the cut table is `Z_ω` itself, so the masses sum to one and the law finishes.

The conditioned law of a proper law at a fixed point in `[0, 1]^V`
(`CountableSkeleton.ProperLaw.fixedPointConditionedLawOn`) and the named law of a table whose tree
total is finite and positive at every rule (`CountableSkeleton.namedLaw`) are its instances.

## Main definitions

* `CountableSkeleton.tableConditionedLawOn` — the conditioned law of a table at a finite fixed
  point, on the system of the rules where the fixed point is positive.
* `CountableSkeleton.cutTable` — a table read on the system of a set `A` of rules: zero on the
  productions that reference a rule outside `A`.

## Main results

* `CountableSkeleton.derivMass_fixedPointDualRows` — at ANY vector positive and finite at every
  rule (no fixed point needed), the mass of a derivation under the rows conditioned by it is
  `Π_{u∈τ} ω(p_u)/fx(R)`.
* `CountableSkeleton.tableConditionedLawOn_rows`,
  `CountableSkeleton.tableConditionedLawOn_rows_eq_zero`,
  `CountableSkeleton.tableConditionedLawOn_rows_pos` — its rows; zero on a production referencing
  a rule with `fx = 0`; positive where the weight is and every reference has `fx > 0`.
* `CountableSkeleton.derivMass_tableConditionedLawOn` — a finished derivation from `R` has mass
  `Π_{u∈τ} ω_A(p_u)/fx(R)`.
* `CountableSkeleton.extinctionVector_le_extinctionVector_cutTable`,
  `CountableSkeleton.extinctionVector_cutTable_le` — `Z_ω ≤ Z_{ω_A} ≤ fx` on `A`, at any finite
  fixed point; `CountableSkeleton.extinctionVector_cutTable_extinctionVector` — equality at the
  least solution.
* `CountableSkeleton.tsum_derivMass_tableConditionedLawOn` — the masses from `R` sum to
  `Z_{ω_A}(R)/fx(R)`; `CountableSkeleton.isFinishing_tableConditionedLawOn_extinctionVector` — at
  the least solution the conditioned law finishes.
* `CountableSkeleton.expectedCharge_tableConditionedLawOn_extinctionVector`,
  `CountableSkeleton.expectedSize_tableConditionedLawOn_extinctionVector` — at the least solution
  the expected charge (any charge) and the expected size are the `ω_A`-weighted accumulated charge
  and size over the finished derivations, divided by the tree total.
* `CountableSkeleton.tableConditionedLawOn_rows_pos_iff` — a production has positive conditioned
  probability iff its cut weight is nonzero.
* `CountableSkeleton.tableConditionedLawOn_extinctionVector_eq_namedLaw` — at the least solution
  the conditioned law is the named law of the cut table on `{Z_ω > 0}`.
* `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn_eq_tableConditionedLawOn`,
  `CountableSkeleton.tableConditionedLawOn_rows_eq_namedLaw` — the two instances.

## Modeling decisions

* **A law on a sub-skeleton.** The rows are read only where `fx > 0`; the law lives on the system
  of those rules, whose productions keep their references into the set. The productions that leave
  the set have probability zero, so cutting their references loses no mass.
* **The cut table.** On the system of `A` the weight table is read as `ω_A`: `ω` on a production
  staying in `A`, zero on one that leaves it. The conditioned law of the table at `fx` is the
  conditioned law of `ω_A` at `fx` restricted to `A`
  (`CountableSkeleton.fixedPointDualRows_cutTable`).
* **Finite at every rule.** The fixed point is assumed finite everywhere; the rows only use
  finiteness on `A`.
* **Read, never installed.** The conditioned law is named by a formula on the table and the
  vector; no row of any pricing is changed by forming it.

## Scope

* At a fixed point other than the least, the masses of the finished derivations sum to
  `Z_{ω_A}(R)/fx(R)` (`CountableSkeleton.tsum_derivMass_tableConditionedLawOn`), which may be below
  one; what the remaining mass is (infinite derivations) is not stated here.
* No uniqueness of the fixed point and no criterion for `fx > 0` is claimed.

## Tags

countable skeleton, weight table, tree system, fixed point, conditioned law, named law,
Doob transform
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Masses at any positive finite vector -/

/-- **The masses of the conditioned rows telescope at any positive finite vector**: when `fx` is
finite and positive at every rule, the mass of a derivation `τ` from `R` under the rows
`ω(p)·Π_S fx(S)^{c_p(S)}/fx(R)` is `Π_{u∈τ} ω(p_u)/fx(R)`; no fixed point is needed. -/
theorem derivMass_fixedPointDualRows (ω : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞)
    (h0 : ∀ R, fx R ≠ 0) (htop : ∀ R, fx R ≠ ⊤) {R : V} (τ : G.Derivation R) :
    G.derivMass (G.fixedPointDualRows ω fx) τ = G.derivMass ω τ / fx R := by
  induction τ with
  | @node R p ch ih =>
    have hone : (∏ S ∈ (G.mult R p).support, fx S ^ G.mult R p S) *
        ∏ S ∈ (G.mult R p).support, (fx S)⁻¹ ^ G.mult R p S = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun S _ => ?_
      rw [← mul_pow, ENNReal.mul_inv_cancel (h0 S) (htop S), one_pow]
    have hch : ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass (G.fixedPointDualRows ω fx) (ch S i) =
        (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) *
          ∏ S ∈ (G.mult R p).support, (fx S)⁻¹ ^ G.mult R p S := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun S _ => ?_
      simp_rw [ih, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [derivMass_node, derivMass_node, hch, fixedPointDualRows_apply, Finsupp.prod,
      div_eq_mul_inv, div_eq_mul_inv]
    calc ω R p * (∏ S ∈ (G.mult R p).support, fx S ^ G.mult R p S) * (fx R)⁻¹ *
          ((∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) *
            ∏ S ∈ (G.mult R p).support, (fx S)⁻¹ ^ G.mult R p S) =
        ω R p * (∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass ω (ch S i)) * (fx R)⁻¹ *
          ((∏ S ∈ (G.mult R p).support, fx S ^ G.mult R p S) *
            ∏ S ∈ (G.mult R p).support, (fx S)⁻¹ ^ G.mult R p S) := by ring
      _ = _ := by rw [hone, mul_one]

/-! ### The conditioned law of a table -/

/-- **The conditioned law of a weight table at a fixed point** `fx` of its tree system, finite at
every rule: the law on the system of `{R | 0 < fx R}` whose row at `R` is
`ω(p)·Π_S fx(S)^{c_p(S)}/fx(R)`. -/
def tableConditionedLawOn (ω : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞)
    (hfix : G.generatingMap ω fx = fx) (hfin : ∀ R, fx R ≠ ⊤) :
    (G.componentSkeleton {R | 0 < fx R}).ProperLaw where
  productionLaw R := ⟨fun p => G.fixedPointDualRows ω fx R.1 p,
    ENNReal.summable.hasSum_iff.mpr
      (tsum_fixedPointDualRows hfix (show 0 < fx R.1 from R.2).ne' (hfin R.1))⟩

variable {ω : ∀ R, G.Production R → ℝ≥0∞} {fx : V → ℝ≥0∞}

/-- The rows of the conditioned law of a table at a fixed point finite at every rule are the rows
conditioned by the fixed point. -/
theorem tableConditionedLawOn_rows (hfix : G.generatingMap ω fx = fx) (hfin : ∀ R, fx R ≠ ⊤)
    (R : {R | 0 < fx R}) (p : G.Production R.1) :
    (G.tableConditionedLawOn ω fx hfix hfin).rows R p = G.fixedPointDualRows ω fx R.1 p := rfl

/-- **A production that references a rule where the fixed point vanishes has probability zero under
the conditioned law of a table** at a fixed point finite at every rule. -/
theorem tableConditionedLawOn_rows_eq_zero (hfix : G.generatingMap ω fx = fx)
    (hfin : ∀ R, fx R ≠ ⊤) (R : {R | 0 < fx R}) (p : G.Production R.1) {S : V}
    (hS : G.mult R.1 p S ≠ 0) (hS0 : fx S = 0) :
    (G.tableConditionedLawOn ω fx hfix hfin).rows R p = 0 := by
  rw [tableConditionedLawOn_rows, fixedPointDualRows_apply, Finsupp.prod,
    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hS) (by rw [hS0, zero_pow hS]), mul_zero,
    ENNReal.zero_div]

/-- **The conditioned law of a table at a fixed point finite at every rule is positive wherever the
weight is** and every reference lies where the fixed point is positive. -/
theorem tableConditionedLawOn_rows_pos (hfix : G.generatingMap ω fx = fx)
    (hfin : ∀ R, fx R ≠ ⊤) (R : {R | 0 < fx R}) (p : G.Production R.1) (hω : ω R.1 p ≠ 0)
    (href : ∀ S, G.mult R.1 p S ≠ 0 → 0 < fx S) :
    0 < (G.tableConditionedLawOn ω fx hfix hfin).rows R p := by
  rw [tableConditionedLawOn_rows, fixedPointDualRows_apply, Finsupp.prod]
  refine ENNReal.div_pos_iff.mpr ⟨mul_ne_zero hω ?_, hfin R.1⟩
  exact Finset.prod_ne_zero_iff.mpr fun S hS =>
    pow_ne_zero _ (href S (Finsupp.mem_support_iff.1 hS)).ne'

/-! ### The cut table -/

open scoped Classical in
/-- **A table read on the system of a set `A` of rules**: `ω(p)` on a production whose references
all lie in `A`, zero on a production that references a rule outside `A`. -/
def cutTable (ω : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) :
    ∀ R, (G.componentSkeleton A).Production R → ℝ≥0∞ :=
  fun R p => if ∀ S, G.mult R.1 p S ≠ 0 → S ∈ A then ω R.1 p else 0

theorem cutTable_of_forall {A : Set V} {R : A} {p : G.Production R.1}
    (h : ∀ S, G.mult R.1 p S ≠ 0 → S ∈ A) : G.cutTable ω A R p = ω R.1 p := by
  rw [cutTable, if_pos h]

theorem cutTable_of_exists {A : Set V} {R : A} {p : G.Production R.1} {S : V}
    (hS : G.mult R.1 p S ≠ 0) (hSA : S ∉ A) : G.cutTable ω A R p = 0 := by
  simp only [cutTable, ite_eq_right_iff]
  exact fun h => absurd (h S hS) hSA

open scoped Classical in
/-- The product over a production's references of the values of a vector vanishing off `A` is the
product over the references in the system of `A` when the references stay in `A`, and zero
otherwise. -/
theorem prod_mult_eq_cut (A : Set V) {R : A} (p : G.Production R.1) (f : V → ℝ≥0∞)
    (hf : ∀ S, S ∉ A → f S = 0) :
    (G.mult R.1 p).prod (fun S k => f S ^ k) =
      if ∀ S, G.mult R.1 p S ≠ 0 → S ∈ A then
        ((G.componentSkeleton A).mult R p).prod (fun S k => f S.1 ^ k) else 0 := by
  rw [prod_mult_eq_componentSkeleton_mul A p f]
  split_ifs with h
  · rw [Finset.prod_eq_one fun S hS => absurd (h S (Finsupp.mem_support_iff.1
      (Finset.mem_filter.1 hS).1)) (Finset.mem_filter.1 hS).2, mul_one]
  · push Not at h
    obtain ⟨S, hS, hSA⟩ := h
    rw [Finset.prod_eq_zero (i := S) (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hS, hSA⟩)
      (by rw [hf S hSA, zero_pow hS]), mul_zero]

/-- **The conditioned rows of the cut table**: on the system of `{fx > 0}` the rows conditioned by
`fx` of the cut table are the rows conditioned by `fx` of the table. -/
theorem fixedPointDualRows_cutTable (ω : ∀ R, G.Production R → ℝ≥0∞) (fx : V → ℝ≥0∞) :
    (G.componentSkeleton {R | 0 < fx R}).fixedPointDualRows (G.cutTable ω {R | 0 < fx R})
        (fun R => fx R.1) = fun R p => G.fixedPointDualRows ω fx R.1 p := by
  classical
  funext R p
  have hf : ∀ S, S ∉ {R | 0 < fx R} → fx S = 0 := fun S hS => by
    simpa [pos_iff_ne_zero] using hS
  rw [fixedPointDualRows_apply, fixedPointDualRows_apply, prod_mult_eq_cut _ p fx hf, cutTable]
  split_ifs <;> simp

/-- **The masses of the conditioned law of a table**: a finished derivation from `R` of the system
of `{fx > 0}` has mass `Π_{u∈τ} ω_A(p_u)/fx(R)`, `ω_A` the cut table, at a fixed point `fx` finite
at every rule. -/
theorem derivMass_tableConditionedLawOn (hfix : G.generatingMap ω fx = fx)
    (hfin : ∀ R, fx R ≠ ⊤) {R : {R | 0 < fx R}}
    (τ : (G.componentSkeleton {R | 0 < fx R}).Derivation R) :
    (G.componentSkeleton {R | 0 < fx R}).derivMass (G.tableConditionedLawOn ω fx hfix hfin).rows τ =
      (G.componentSkeleton {R | 0 < fx R}).derivMass (G.cutTable ω {R | 0 < fx R}) τ / fx R.1 := by
  have hrows : (G.tableConditionedLawOn ω fx hfix hfin).rows =
      (G.componentSkeleton {R | 0 < fx R}).fixedPointDualRows (G.cutTable ω {R | 0 < fx R})
        (fun R => fx R.1) := by
    rw [fixedPointDualRows_cutTable]; rfl
  rw [hrows]
  exact derivMass_fixedPointDualRows (G := G.componentSkeleton {R | 0 < fx R}) _ _
    (fun R => (show 0 < fx R.1 from R.2).ne') (fun R => hfin R.1) τ

/-- **The conditioned law of a table is positive exactly where the cut table is**: at a fixed point
`fx` finite at every rule, a production of a rule of `{fx > 0}` has positive conditioned probability
iff its weight is nonzero and it stays in the set. -/
theorem tableConditionedLawOn_rows_pos_iff (hfix : G.generatingMap ω fx = fx)
    (hfin : ∀ R, fx R ≠ ⊤) (R : {R | 0 < fx R}) (p : G.Production R.1) :
    0 < (G.tableConditionedLawOn ω fx hfix hfin).rows R p ↔
      G.cutTable ω {R | 0 < fx R} R p ≠ 0 := by
  classical
  constructor
  · intro hpos hcut
    by_cases h : ∀ S, G.mult R.1 p S ≠ 0 → S ∈ {R | 0 < fx R}
    · rw [cutTable_of_forall h] at hcut
      rw [tableConditionedLawOn_rows, fixedPointDualRows_apply, hcut, zero_mul,
        ENNReal.zero_div] at hpos
      exact lt_irrefl _ hpos
    · push Not at h
      obtain ⟨S, hS, hSA⟩ := h
      rw [tableConditionedLawOn_rows_eq_zero hfix hfin R p hS
        (by simpa [pos_iff_ne_zero] using hSA)] at hpos
      exact lt_irrefl _ hpos
  · intro hcut
    by_cases h : ∀ S, G.mult R.1 p S ≠ 0 → S ∈ {R | 0 < fx R}
    · rw [cutTable_of_forall h] at hcut
      exact tableConditionedLawOn_rows_pos hfix hfin R p hcut h
    · push Not at h
      obtain ⟨S, hS, hSA⟩ := h
      exact absurd (cutTable_of_exists hS hSA) hcut

/-! ### The tree total of the cut table -/

/-- At a fixed point of the table's tree system, the fixed point read on `{fx > 0}` is a fixed
point of the cut table's tree system. -/
theorem generatingMap_cutTable (hfix : G.generatingMap ω fx = fx) :
    (G.componentSkeleton {R | 0 < fx R}).generatingMap (G.cutTable ω {R | 0 < fx R})
      (fun R => fx R.1) = fun R => fx R.1 := by
  classical
  funext R
  have hf : ∀ S, S ∉ {R | 0 < fx R} → fx S = 0 := fun S hS => by
    simpa [pos_iff_ne_zero] using hS
  rw [generatingMap_apply, ← congrFun hfix R.1, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [prod_mult_eq_cut _ p fx hf, cutTable]
  split_ifs <;> simp

/-- **The tree total of the cut table is at most the fixed point** on `{fx > 0}`. -/
theorem extinctionVector_cutTable_le (hfix : G.generatingMap ω fx = fx) (R : {R | 0 < fx R}) :
    (G.componentSkeleton {R | 0 < fx R}).extinctionVector (G.cutTable ω {R | 0 < fx R}) R ≤
      fx R.1 :=
  extinctionVector_le_of_generatingMap_le (generatingMap_cutTable hfix).le R

/-- **The tree total of the table is at most that of the cut table** on `{fx > 0}`, at any fixed
point `fx` of the table's tree system. -/
theorem extinctionVector_le_extinctionVector_cutTable (hfix : G.generatingMap ω fx = fx)
    (R : {R | 0 < fx R}) :
    G.extinctionVector ω R.1 ≤
      (G.componentSkeleton {R | 0 < fx R}).extinctionVector (G.cutTable ω {R | 0 < fx R}) R := by
  classical
  set ZA := (G.componentSkeleton {R | 0 < fx R}).extinctionVector
    (G.cutTable ω {R | 0 < fx R}) with hZA
  set s : V → ℝ≥0∞ := fun S => if h : 0 < fx S then ZA ⟨S, h⟩ else 0 with hs
  have hsle : s ≤ fx := fun S => by
    simp only [hs]
    split_ifs with h
    · exact extinctionVector_cutTable_le hfix ⟨S, h⟩
    · exact zero_le
  have hs0 : ∀ S, S ∉ {R | 0 < fx R} → s S = 0 := fun S hS => by
    simp only [hs]; exact dif_neg hS
  have hsup : G.generatingMap ω s ≤ s := fun T => by
    by_cases hT : 0 < fx T
    · have hfixA := congrFun (generatingMap_extinctionVector
        (G := G.componentSkeleton {R | 0 < fx R}) (G.cutTable ω {R | 0 < fx R})) ⟨T, hT⟩
      rw [generatingMap_apply] at hfixA
      rw [generatingMap_apply, show s T = ZA ⟨T, hT⟩ by simp [hs, hT], hZA, ← hfixA]
      refine le_of_eq (tsum_congr fun p => ?_)
      rw [prod_mult_eq_cut {R | 0 < fx R} (R := ⟨T, hT⟩) p s hs0, cutTable]
      split_ifs
      · congr 1
        exact Finset.prod_congr rfl fun S _ => by
          simp only [hs, dif_pos (show 0 < fx S.1 from S.2), hZA]
      · simp
    · have h0 : fx T = 0 := by simpa [pos_iff_ne_zero] using hT
      calc G.generatingMap ω s T ≤ G.generatingMap ω fx T := (G.generatingMap ω).monotone hsle T
        _ = fx T := congrFun hfix T
        _ = s T := by rw [h0, hs0 T hT]
  have h := extinctionVector_le_of_generatingMap_le hsup R.1
  have hR : s R.1 = ZA R := by simp only [hs]; exact dif_pos R.2
  rw [hR] at h
  exact h

/-- **At the least solution the cut table has the same tree total**: on `{Z_ω > 0}` the tree total
of the cut table is `Z_ω`. -/
theorem extinctionVector_cutTable_extinctionVector (ω : ∀ R, G.Production R → ℝ≥0∞)
    (R : {R | 0 < G.extinctionVector ω R}) :
    (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).extinctionVector
        (G.cutTable ω {R | 0 < G.extinctionVector ω R}) R = G.extinctionVector ω R.1 :=
  le_antisymm (extinctionVector_cutTable_le (generatingMap_extinctionVector ω) R)
    (extinctionVector_le_extinctionVector_cutTable (generatingMap_extinctionVector ω) R)

/-- **The masses from `R` sum to `Z_{ω_A}(R)/fx(R)`**: the finishing probability of the conditioned
law of a table at a finite fixed point is the tree total of the cut table divided by the fixed
point. -/
theorem tsum_derivMass_tableConditionedLawOn (hfix : G.generatingMap ω fx = fx)
    (hfin : ∀ R, fx R ≠ ⊤) (R : {R | 0 < fx R}) :
    ∑' τ : (G.componentSkeleton {R | 0 < fx R}).Derivation R,
        (G.componentSkeleton {R | 0 < fx R}).derivMass
          (G.tableConditionedLawOn ω fx hfix hfin).rows τ =
      (G.componentSkeleton {R | 0 < fx R}).extinctionVector (G.cutTable ω {R | 0 < fx R}) R /
        fx R.1 := by
  simp_rw [derivMass_tableConditionedLawOn hfix hfin, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_derivMass]

/-- **At the least solution the conditioned law of a table finishes**: when the tree total `Z_ω`
is finite at every rule, the conditioned law at `Z_ω` on `{Z_ω > 0}` finishes from every rule. -/
theorem isFinishing_tableConditionedLawOn_extinctionVector
    (hfin : ∀ R, G.extinctionVector ω R ≠ ⊤) :
    (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).IsFinishing
      (G.tableConditionedLawOn ω _ (generatingMap_extinctionVector ω) hfin).rows := by
  funext R
  rw [Pi.one_apply, ← tsum_derivMass, tsum_derivMass_tableConditionedLawOn,
    extinctionVector_cutTable_extinctionVector,
    ENNReal.div_self (show 0 < G.extinctionVector ω R.1 from R.2).ne' (hfin R.1)]

/-- **The expected charge of the conditioned law at the least solution**: at any charge, the
`ω_A`-weighted accumulated charge over the finished derivations from `R`, divided by `Z_ω(R)`, when
the tree total `Z_ω` is finite at every rule; `ω_A` is the cut table on `A = {Z_ω > 0}`. -/
theorem expectedCharge_tableConditionedLawOn_extinctionVector
    (γ : ∀ R, (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Production R → ℝ≥0)
    (hfin : ∀ R, G.extinctionVector ω R ≠ ⊤) (R : {R | 0 < G.extinctionVector ω R}) :
    (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).expectedCharge γ
        (G.tableConditionedLawOn ω _ (generatingMap_extinctionVector ω) hfin).rows R =
      (∑' τ : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R,
        (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) τ * τ.accumulatedCharge γ) /
        G.extinctionVector ω R.1 := by
  have hf := congrFun (isFinishing_tableConditionedLawOn_extinctionVector hfin) R
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ _ hf]
  simp_rw [derivMass_tableConditionedLawOn, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun τ => by ring

/-- **The expected size of the conditioned law at the least solution**: the `ω_A`-weighted size of
the finished derivations from `R`, divided by `Z_ω(R)`, when the tree total `Z_ω` is finite at every
rule; `ω_A` is the cut table on `A = {Z_ω > 0}`. -/
theorem expectedSize_tableConditionedLawOn_extinctionVector
    (hfin : ∀ R, G.extinctionVector ω R ≠ ⊤) (R : {R | 0 < G.extinctionVector ω R}) :
    (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).expectedSize
        (G.tableConditionedLawOn ω _ (generatingMap_extinctionVector ω) hfin).rows R =
      (∑' τ : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).Derivation R,
        (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).derivMass
          (G.cutTable ω {R | 0 < G.extinctionVector ω R}) τ * τ.nodeCount) /
        G.extinctionVector ω R.1 := by
  have hf := congrFun (isFinishing_tableConditionedLawOn_extinctionVector hfin) R
  rw [← tsum_derivMass_mul_nodeCount_eq _ hf]
  simp_rw [derivMass_tableConditionedLawOn, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun τ => by ring

/-- **At the least solution the conditioned law of a table is the named law of its cut table**: when
the tree total `Z_ω` is finite at every rule, on `{Z_ω > 0}` the cut table has tree total `Z_ω`,
finite and positive at every rule there, and its named law is the conditioned law of `ω` at `Z_ω`.
-/
theorem tableConditionedLawOn_extinctionVector_eq_namedLaw
    (hfin : ∀ R, G.extinctionVector ω R ≠ ⊤) :
    G.tableConditionedLawOn ω _ (generatingMap_extinctionVector ω) hfin =
      (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).namedLaw
        (G.cutTable ω {R | 0 < G.extinctionVector ω R})
        (fun R => by rw [extinctionVector_cutTable_extinctionVector]; exact R.2.ne')
        (fun R => by rw [extinctionVector_cutTable_extinctionVector]; exact hfin R.1) := by
  have hZ : (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).extinctionVector
      (G.cutTable ω {R | 0 < G.extinctionVector ω R}) = fun R => G.extinctionVector ω R.1 :=
    funext (extinctionVector_cutTable_extinctionVector ω)
  ext R p
  change G.fixedPointDualRows ω (G.extinctionVector ω) R.1 p =
    (G.componentSkeleton {R | 0 < G.extinctionVector ω R}).extinctionDualRows
      (G.cutTable ω {R | 0 < G.extinctionVector ω R}) R p
  rw [← fixedPointDualRows_extinctionVector, hZ, fixedPointDualRows_cutTable]

/-! ### The two instances -/

/-- **The conditioned law of a proper law at a fixed point is the table's**: for a law `Q` and a
fixed point of its tree system in `[0, 1]^V`, `Q_fx` on `{fx > 0}` is the conditioned law of the
table `Q.rows` at `fx`. -/
theorem ProperLaw.fixedPointConditionedLawOn_eq_tableConditionedLawOn (Q : G.ProperLaw)
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) :
    Q.fixedPointConditionedLawOn fx hfx = G.tableConditionedLawOn Q.rows fx hfx.2
      (fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hfx.1 R)) := rfl

/-- **The named law is the table's conditioned law at its tree total**: when `Z_ω` is finite and
positive at every rule, the rows of the conditioned law of `ω` at `Z_ω` are those of
`CountableSkeleton.namedLaw`. -/
theorem tableConditionedLawOn_rows_eq_namedLaw (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) (R : {R | 0 < G.extinctionVector ω R})
    (p : G.Production R.1) :
    (G.tableConditionedLawOn ω _ (generatingMap_extinctionVector ω) htop).rows R p =
      (G.namedLaw ω h0 htop).rows R.1 p := rfl

end CountableSkeleton

end PricedGrammars

end
