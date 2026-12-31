/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.FirstReturnLeastFixedPoint
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.OpenBlockMoments

/-!
# Two grammars linked at one rule each

Let `G` and `H` be countable skeletons with rules `a` and `b`. Their linked sum has the rules of
both. A production of `G` keeps its references and gains one reference to `b` for every reference
it has to `a`; a production `r` of `H` keeps its references and gains `κ r` references to `a`. With
the rows of a law of `G` and of a law of `H` this is a law on the linked sum whose mean matrix is
that of `G` on the rules of `G`, that of `H` on the rules of `H`, with the two links between them.

If the linked sum is productive, both laws are strictly positive, the law of `H` finishes, the cut
derivations of `G` at `a` finish from `a`, and `(1 + g)·frm_a(1) ≤ 1`, where `frm_a(1)` is the
first-return mass of `G` at `a` and `g` the expected number of links to `a` below `b` in `H`, then
the linked law finishes from `a`. If the law of `G` does not finish, neither does the linked law.
The global rate at the rules of `H` does not fall.

## Main definitions

* `CountableSkeleton.linkedSum`, `CountableSkeleton.ProperLaw.linkedSum` — the skeleton and the law.

## Main results

* `CountableSkeleton.linkedSum_refCount_le` — boundedly many references per production.
* `CountableSkeleton.generatingMap_linkedSum_inl`, `CountableSkeleton.generatingMap_linkedSum_inr` —
  the tree system.
* `CountableSkeleton.meanMatrix_linkedSum` — two laws of `G` with one mean matrix give linked laws
  with one mean matrix.
* `CountableSkeleton.extinctionVector_linkedSum_inl_le` — the finishing probabilities at the rules
  of `G` are at most those of `G`.
* `CountableSkeleton.firstReturnMass_linkedSum_le` — the first-return mass at `a`.
* `CountableSkeleton.extinctionVector_linkedSum_inl_eq_one` — the linked law finishes from `a`.
* `CountableSkeleton.globalRate_le_globalRate_linkedSum` — the global rate at the rules of `H`.

## Modeling decisions

* The rules are the sum type `V ⊕ W`; the productions of a rule are those of its grammar.
* The number of links from `G` is the number of references to `a`, so that two laws of `G` with one
  mean matrix give linked laws with one mean matrix.

## Scope

A construction for witness grammars. Nothing is said about the local rate.

## Tags

countable skeleton, sum of grammars, mean matrix, finishing, first-return mass, global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u

variable {V W : Type*} (G : CountableSkeleton.{_, u} V) (H : CountableSkeleton.{_, u} W) (a : V)
  (b : W) (κ : ∀ S, H.Production S → ℕ)

/-- **The linked sum**: the rules of `G` and of `H`; every reference of `G` to `a` is accompanied by
one to `b`, and a production `r` of `H` gains `κ r` references to `a`. -/
abbrev linkedSum : CountableSkeleton (V ⊕ W) where
  Production
    | .inl R => G.Production R
    | .inr S => H.Production S
  countable
    | .inl R => G.countable R
    | .inr S => H.countable S
  nonempty
    | .inl R => G.nonempty R
    | .inr S => H.nonempty S
  mult
    | .inl R => fun p => (G.mult R p).embDomain Function.Embedding.inl +
        Finsupp.single (Sum.inr b) (G.mult R p a)
    | .inr S => fun r => (H.mult S r).embDomain Function.Embedding.inr +
        Finsupp.single (Sum.inl a) (κ S r)

variable {G H}

/-- Renaming the elements of a multiset keeps its size. -/
theorem degree_embDomain {ι ι' : Type*} (e : ι ↪ ι') (f : ι →₀ ℕ) :
    (f.embDomain e).degree = f.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self]

/-- **A production of the linked sum has at most `max (2·bG) (bH + bk)` references** where every
production of `G` has at most `bG`, every production of `H` at most `bH`, and the number `κ` of
links of a production of `H` is at most `bk`. -/
theorem linkedSum_refCount_le {bG bH bk : ℕ} (hG : G.RefsBoundedBy bG) (hH : H.RefsBoundedBy bH)
    (hκ : ∀ S r, κ S r ≤ bk) :
    (G.linkedSum H a b κ).RefsBoundedBy (max (bG + bG) (bH + bk)) := by
  rintro (R | S) p
  · refine le_trans ?_ (le_max_left _ _)
    change ((G.mult R p).embDomain Function.Embedding.inl +
      Finsupp.single (Sum.inr b) (G.mult R p a) : V ⊕ W →₀ ℕ).degree ≤ _
    rw [map_add, Finsupp.degree_single, degree_embDomain]
    exact add_le_add (hG R p) ((Finsupp.le_degree a _).trans (hG R p))
  · refine le_trans ?_ (le_max_right _ _)
    change ((H.mult S p).embDomain Function.Embedding.inr +
      Finsupp.single (Sum.inl a) (κ S p) : V ⊕ W →₀ ℕ).degree ≤ _
    rw [map_add, Finsupp.degree_single, degree_embDomain]
    exact add_le_add (hH S p) (hκ S p)

/-- **The linked law**: the rows of the two laws. -/
def ProperLaw.linkedSum (P : G.ProperLaw) (Q : H.ProperLaw) :
    (G.linkedSum H a b κ).ProperLaw where
  productionLaw
    | .inl R => P.productionLaw R
    | .inr S => Q.productionLaw S

variable (P : G.ProperLaw) (Q : H.ProperLaw)

theorem linkedSum_rows_inl (R : V) : (P.linkedSum a b κ Q).rows (.inl R) = P.rows R := rfl

theorem linkedSum_rows_inr (S : W) : (P.linkedSum a b κ Q).rows (.inr S) = Q.rows S := rfl

theorem isPositiveLaw_linkedSum (hP : IsPositiveLaw P) (hQ : IsPositiveLaw Q) :
    IsPositiveLaw (P.linkedSum a b κ Q)
  | .inl R => hP R
  | .inr S => hQ S

/-! ### The tree system -/

/-- **The tree system at a rule of `G`.** -/
theorem generatingMap_linkedSum_inl (z : V ⊕ W → ℝ≥0∞) (R : V) :
    (G.linkedSum H a b κ).generatingMap (P.linkedSum a b κ Q).rows z (.inl R) =
      ∑' p, P.rows R p * (((G.mult R p).prod fun S k => z (.inl S) ^ k) *
        z (.inr b) ^ G.mult R p a) := by
  rw [generatingMap_apply]
  refine tsum_congr fun p => ?_
  change P.rows R p * ((G.mult R p).embDomain Function.Embedding.inl +
    Finsupp.single (Sum.inr b) (G.mult R p a)).prod _ = _
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_embDomain, Finsupp.prod_single_index (by exact pow_zero _)]
  rfl

/-- **The tree system at a rule of `H`.** -/
theorem generatingMap_linkedSum_inr (z : V ⊕ W → ℝ≥0∞) (S : W) :
    (G.linkedSum H a b κ).generatingMap (P.linkedSum a b κ Q).rows z (.inr S) =
      ∑' r, Q.rows S r * (((H.mult S r).prod fun T k => z (.inr T) ^ k) *
        z (.inl a) ^ κ S r) := by
  rw [generatingMap_apply]
  refine tsum_congr fun r => ?_
  change Q.rows S r * ((H.mult S r).embDomain Function.Embedding.inr +
    Finsupp.single (Sum.inl a) (κ S r)).prod _ = _
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_embDomain, Finsupp.prod_single_index (by exact pow_zero _)]
  rfl

/-- **At the rules of `G` the finishing probabilities do not rise.** -/
theorem extinctionVector_linkedSum_inl_le (R : V) :
    (G.linkedSum H a b κ).extinctionVector (P.linkedSum a b κ Q).rows (.inl R) ≤
      G.extinctionVector P.rows R := by
  refine extinctionVector_le_of_generatingMap_le
    (s := Sum.elim (G.extinctionVector P.rows) 1) (fun x => ?_) (.inl R)
  rcases x with R | S
  · rw [generatingMap_linkedSum_inl]
    refine le_of_eq ?_
    conv_rhs => rw [Sum.elim_inl, ← generatingMap_extinctionVector, generatingMap_apply]
    simp
  · rw [generatingMap_linkedSum_inr, Sum.elim_inr, Pi.one_apply, ← Q.tsum_rows S]
    refine ENNReal.tsum_le_tsum fun r => mul_le_of_le_one_right' (mul_le_one' ?_ ?_)
    · simp [Finsupp.prod]
    · exact pow_le_one₀ zero_le (extinctionVector_le_one P a)

/-! ### The mean matrix -/

/-- **The mean number of links** to `a` at a rule of `H`. -/
def meanLinks (S : W) : ℝ≥0∞ := ∑' r, Q.rows S r * (κ S r : ℝ≥0∞)

theorem linkedSum_mult_inl_inl (R : V) (p : G.Production R) (S : V) :
    (G.linkedSum H a b κ).mult (.inl R) p (.inl S) = G.mult R p S := by
  change ((G.mult R p).embDomain Function.Embedding.inl +
    Finsupp.single (Sum.inr b) (G.mult R p a) : V ⊕ W →₀ ℕ) (Function.Embedding.inl S) = _
  rw [Finsupp.add_apply, Finsupp.embDomain_apply_self, Finsupp.single_eq_of_ne (by simp), add_zero]

open Classical in
theorem linkedSum_mult_inl_inr (R : V) (p : G.Production R) (S : W) :
    (G.linkedSum H a b κ).mult (.inl R) p (.inr S) = if S = b then G.mult R p a else 0 := by
  change ((G.mult R p).embDomain Function.Embedding.inl +
    Finsupp.single (Sum.inr b) (G.mult R p a) : V ⊕ W →₀ ℕ) (Sum.inr S) = _
  rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp), zero_add,
    Finsupp.single_apply]
  simp [eq_comm]

theorem linkedSum_mult_inr_inr (S : W) (r : H.Production S) (T : W) :
    (G.linkedSum H a b κ).mult (.inr S) r (.inr T) = H.mult S r T := by
  change ((H.mult S r).embDomain Function.Embedding.inr +
    Finsupp.single (Sum.inl a) (κ S r) : V ⊕ W →₀ ℕ) (Function.Embedding.inr T) = _
  rw [Finsupp.add_apply, Finsupp.embDomain_apply_self, Finsupp.single_eq_of_ne (by simp), add_zero]

open Classical in
theorem linkedSum_mult_inr_inl (S : W) (r : H.Production S) (R : V) :
    (G.linkedSum H a b κ).mult (.inr S) r (.inl R) = if R = a then κ S r else 0 := by
  change ((H.mult S r).embDomain Function.Embedding.inr +
    Finsupp.single (Sum.inl a) (κ S r) : V ⊕ W →₀ ℕ) (Sum.inl R) = _
  rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp), zero_add,
    Finsupp.single_apply]
  simp [eq_comm]

theorem meanMatrix_linkedSum_inl_inl (R S : V) :
    (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inl R) (.inl S) =
      G.meanMatrix P.rows R S := by
  rw [meanMatrix_apply, meanMatrix_apply]
  exact tsum_congr fun p => congrArg (fun k : ℕ => P.rows R p * (k : ℝ≥0∞))
    (linkedSum_mult_inl_inl a b κ R p S)

open Classical in
theorem meanMatrix_linkedSum_inl_inr (R : V) (S : W) :
    (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inl R) (.inr S) =
      if S = b then G.meanMatrix P.rows R a else 0 := by
  rw [meanMatrix_apply]
  refine (tsum_congr fun p => congrArg (fun k : ℕ => P.rows R p * (k : ℝ≥0∞))
    (linkedSum_mult_inl_inr a b κ R p S)).trans ?_
  split_ifs
  · rw [meanMatrix_apply]
  · simp

theorem meanMatrix_linkedSum_inr_inr (S T : W) :
    (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inr S) (.inr T) =
      H.meanMatrix Q.rows S T := by
  rw [meanMatrix_apply, meanMatrix_apply]
  exact tsum_congr fun r => congrArg (fun k : ℕ => Q.rows S r * (k : ℝ≥0∞))
    (linkedSum_mult_inr_inr a b κ S r T)

open Classical in
theorem meanMatrix_linkedSum_inr_inl (S : W) (R : V) :
    (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inr S) (.inl R) =
      if R = a then meanLinks κ Q S else 0 := by
  rw [meanMatrix_apply]
  refine (tsum_congr fun r => congrArg (fun k : ℕ => Q.rows S r * (k : ℝ≥0∞))
    (linkedSum_mult_inr_inl a b κ S r R)).trans ?_
  split_ifs
  · rfl
  · simp

/-- **Two laws of `G` with one mean matrix give linked laws with one mean matrix.** -/
theorem meanMatrix_linkedSum {P' : G.ProperLaw} (h : G.meanMatrix P.rows = G.meanMatrix P'.rows) :
    (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows =
      (G.linkedSum H a b κ).meanMatrix (P'.linkedSum a b κ Q).rows := by
  funext x y
  rcases x with R | S <;> rcases y with R' | S'
  · rw [meanMatrix_linkedSum_inl_inl, meanMatrix_linkedSum_inl_inl, h]
  · rw [meanMatrix_linkedSum_inl_inr, meanMatrix_linkedSum_inl_inr, h]
  · rw [meanMatrix_linkedSum_inr_inl, meanMatrix_linkedSum_inr_inl]
  · rw [meanMatrix_linkedSum_inr_inr, meanMatrix_linkedSum_inr_inr]

/-- **The global rate at the rules of `H` does not fall.** -/
theorem globalRate_le_globalRate_linkedSum (S : W) :
    H.globalRate Q.rows S ≤
      (G.linkedSum H a b κ).globalRate (P.linkedSum a b κ Q).rows (.inr S) := by
  rw [globalRate_eq, globalRate_eq]
  set K := H.meanMatrix Q.rows
  set L := (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows
  have h : ∀ (n : ℕ) (T : W), (K ^ n • fun _ : W => (1 : ℝ≥0∞)) T ≤
      (L ^ n • fun _ : V ⊕ W => (1 : ℝ≥0∞)) (Sum.inr T) := fun n => by
    induction n with
    | zero => intro T; rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih =>
      intro T
      rw [(NonnegKernel.pow_succ_smul K n _).2, (NonnegKernel.pow_succ_smul L n _).2,
        NonnegKernel.smul_apply, NonnegKernel.smul_apply,
        ENNReal.summable.tsum_sum (f := fun x => L (.inr T) x * _) ENNReal.summable]
      refine le_trans (ENNReal.tsum_le_tsum fun U => ?_) le_add_self
      exact (mul_le_mul_right (ih U) _).trans_eq
        (congrArg (· * _) (meanMatrix_linkedSum_inr_inr a b κ P Q T U).symm)
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (h n S) (by positivity)) (by isBoundedDefault) (by isBoundedDefault)

/-- **The first-return mass at `a`**: at most `1 + g` times that of `G`, with `g` the expected
number of links to `a` below `b`. -/
theorem firstReturnMass_linkedSum_le :
    (G.linkedSum H a b κ).firstReturnMass (P.linkedSum a b κ Q).rows (.inl a) ≤
      (1 + (H.meanMatrix Q.rows).potential (meanLinks κ Q) b) * G.firstReturnMass P.rows a := by
  rw [firstReturnMass_eq, firstReturnMass_eq, NonnegKernel.evalENNReal_firstReturnSeries_one_eq_lfp,
    NonnegKernel.evalENNReal_firstReturnSeries_one_eq_lfp]
  set K := G.meanMatrix P.rows
  set N := H.meanMatrix Q.rows
  set g := N.potential (meanLinks κ Q) with hg
  set f := OrderHom.lfp (NonnegKernel.affineOrderHom (NonnegKernel.taboo K {a}) fun i => K i a)
    with hf
  have hfix : ∀ R, K R a + (NonnegKernel.taboo K {a} • f) R = f R := fun R =>
    congrFun (OrderHom.map_lfp (NonnegKernel.affineOrderHom (NonnegKernel.taboo K {a})
      fun i => K i a)) R
  refine OrderHom.lfp_le _ (a := Sum.elim (fun R => (1 + g b) * f R) g) (fun x => ?_) (.inl a)
  rcases x with R | S
  · change (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inl R) (.inl a) +
      (NonnegKernel.taboo _ {Sum.inl a} • Sum.elim (fun R => (1 + g b) * f R) g)
      (Sum.inl R) ≤ (1 + g b) * f R
    rw [meanMatrix_linkedSum_inl_inl, NonnegKernel.taboo_smul_eq_smul_indicator_compl,
      NonnegKernel.smul_apply, ENNReal.summable.tsum_sum (f := fun x =>
        (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inl R) x * _)
        ENNReal.summable]
    have h1 : ∑' S : V, (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows
        (.inl R) (.inl S) * ({Sum.inl a}ᶜ : Set (V ⊕ W)).indicator
          (Sum.elim (fun R => (1 + g b) * f R) g) (.inl S) =
        (1 + g b) * (NonnegKernel.taboo K {a} • f) R := by
      rw [NonnegKernel.taboo_smul_eq_smul_indicator_compl, NonnegKernel.smul_apply,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun S => ?_
      rw [meanMatrix_linkedSum_inl_inl]
      by_cases hS : S = a
      · subst hS
        rw [Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
        simp
      · rw [Set.indicator_of_mem (by simpa using hS), Set.indicator_of_mem (by simpa using hS),
          Sum.elim_inl]
        ring
    have h2 : ∑' S : W, (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows
        (.inl R) (.inr S) * ({Sum.inl a}ᶜ : Set (V ⊕ W)).indicator
          (Sum.elim (fun R => (1 + g b) * f R) g) (.inr S) = K R a * g b := by
      rw [tsum_eq_single b fun S hS => by rw [meanMatrix_linkedSum_inl_inr, if_neg hS, zero_mul],
        meanMatrix_linkedSum_inl_inr, if_pos rfl, Set.indicator_of_mem (by simp), Sum.elim_inr]
    rw [h1, h2]
    conv_rhs => rw [← hfix R]
    exact le_of_eq (by ring)
  · change (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inr S) (.inl a) +
      (NonnegKernel.taboo _ {Sum.inl a} • Sum.elim (fun R => (1 + g b) * f R) g)
      (Sum.inr S) ≤ g S
    rw [meanMatrix_linkedSum_inr_inl, if_pos rfl, NonnegKernel.taboo_smul_eq_smul_indicator_compl,
      NonnegKernel.smul_apply, ENNReal.summable.tsum_sum (f := fun x =>
        (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows (.inr S) x * _)
        ENNReal.summable]
    have h1 : ∑' R : V, (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows
        (.inr S) (.inl R) * ({Sum.inl a}ᶜ : Set (V ⊕ W)).indicator
          (Sum.elim (fun R => (1 + g b) * f R) g) (.inl R) = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun R => ?_
      rw [meanMatrix_linkedSum_inr_inl]
      by_cases hR : R = a
      · rw [Set.indicator_of_notMem (by simp [hR]), mul_zero]
      · rw [if_neg hR, zero_mul]
    have h2 : ∑' T : W, (G.linkedSum H a b κ).meanMatrix (P.linkedSum a b κ Q).rows
        (.inr S) (.inr T) * ({Sum.inl a}ᶜ : Set (V ⊕ W)).indicator
          (Sum.elim (fun R => (1 + g b) * f R) g) (.inr T) = (N • g) S := by
      rw [NonnegKernel.smul_apply]
      refine tsum_congr fun T => ?_
      rw [meanMatrix_linkedSum_inr_inr, Set.indicator_of_mem (by simp), Sum.elim_inr]
    rw [h1, h2, zero_add]
    exact (congrFun (NonnegKernel.potential_eq N (meanLinks κ Q)) S).ge

/-! ### Finishing -/

/-- The killed region's tree system at `x` is the tree system at any vector that is `1` on `V₀` and
agrees with `x` off it. -/
theorem killedRegion_generatingMap_apply_of_eqOn (T : ∀ R, G.Production R → ℝ≥0∞) {V₀ : Set V}
    {x w : V → ℝ≥0∞} (h1 : ∀ S ∈ V₀, w S = 1) (h2 : ∀ S ∉ V₀, w S = x S) (R : V) :
    (G.killedRegion V₀).generatingMap T x R = G.generatingMap T w R := by
  classical
  rw [killedRegion_generatingMap_apply_one]
  refine congrArg (fun y => G.generatingMap T y R) (funext fun S => ?_)
  by_cases hS : S ∈ V₀
  · rw [Set.piecewise_eq_of_mem _ _ _ hS, h1 S hS, Pi.one_apply]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hS, h2 S hS]

/-- **The derivations of the linked sum cut at `a` finish from `a`** where those of `G` cut at `a`
do and the law of `H` finishes. -/
theorem unfinishedMass_linkedSum_inl_eq_zero (hG : G.unfinishedMass P.rows {a} a = 0)
    (hH : H.IsFinishing Q.rows) :
    (G.linkedSum H a b κ).unfinishedMass (P.linkedSum a b κ Q).rows {.inl a} (.inl a) = 0 := by
  classical
  set z := ((G.linkedSum H a b κ).killedRegion {.inl a}).extinctionVector
    (P.linkedSum a b κ Q).rows with hz
  set w : V ⊕ W → ℝ≥0∞ := fun x => if x = .inl a then 1 else z x with hw
  have hfix : ∀ x, (G.linkedSum H a b κ).generatingMap (P.linkedSum a b κ Q).rows w x = z x :=
    fun x => (killedRegion_generatingMap_apply_of_eqOn _ (V₀ := {.inl a})
      (fun S hS => if_pos hS) (fun S hS => if_neg hS) x).symm.trans
        (congrFun (generatingMap_extinctionVector _) x)
  have hwa : w (.inl a) = 1 := if_pos rfl
  have hwr : ∀ S, w (.inr S) = z (.inr S) := fun S => if_neg (by simp)
  have hzr : ∀ S, z (.inr S) = 1 := fun S => by
    refine le_antisymm (extinctionVector_le_one ((P.linkedSum a b κ Q).toKilledRegion _) _) ?_
    have hle : H.extinctionVector Q.rows ≤ fun S => z (.inr S) :=
      extinctionVector_le_of_generatingMap_le fun S => by
        have h := hfix (.inr S)
        rw [generatingMap_linkedSum_inr, hwa] at h
        rw [← h, generatingMap_apply]
        simp [hwr]
    exact (congrFun hH S).ge.trans (hle S)
  have hzl : (G.killedRegion {a}).extinctionVector P.rows ≤ fun R => z (.inl R) :=
    extinctionVector_le_of_generatingMap_le fun R => by
      have h := hfix (.inl R)
      rw [generatingMap_linkedSum_inl, hwr, hzr] at h
      rw [← h, killedRegion_generatingMap_apply_of_eqOn (V₀ := {a}) (w := fun S => w (.inl S))
        P.rows (fun S hS => by rw [Set.mem_singleton_iff.1 hS]; exact hwa)
        (fun S hS => if_neg fun h' => hS (Sum.inl_injective h')), generatingMap_apply]
      exact le_of_eq (tsum_congr fun p => by rw [one_pow, mul_one])
  have h1 : G.rowMass P.rows {a} a = 1 := by
    have h := rowMass_add_unfinishedMass P {a} a
    rwa [hG, add_zero] at h
  rw [rowMass_eq_extinctionVector] at h1
  rw [unfinishedMass, rowMass_eq_extinctionVector]
  exact tsub_eq_zero_of_le (h1.ge.trans (hzl a))

/-- **The linked law finishes from `a`**: where the derivations of `G` cut at `a` finish from `a`,
the law of `H` finishes, the linked sum is productive, both laws are strictly positive and
`(1 + g)·frm_a(1) ≤ 1`, with `frm_a(1)` the first-return mass of `G` at `a` and `g` the expected
number of links to `a` below `b`. -/
theorem extinctionVector_linkedSum_inl_eq_one
    (hprod : (G.linkedSum H a b κ).Productive) (hP : IsPositiveLaw P) (hQ : IsPositiveLaw Q)
    (hG : G.unfinishedMass P.rows {a} a = 0) (hH : H.IsFinishing Q.rows)
    (hfrm : (1 + (H.meanMatrix Q.rows).potential (meanLinks κ Q) b) *
      G.firstReturnMass P.rows a ≤ 1) :
    (G.linkedSum H a b κ).extinctionVector (P.linkedSum a b κ Q).rows (.inl a) = 1 :=
  (extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hprod
    (isPositiveLaw_linkedSum a b κ P Q hP hQ) _).2
    ⟨unfinishedMass_linkedSum_inl_eq_zero a b κ P Q hG hH,
      (firstReturnMass_linkedSum_le a b κ P Q).trans hfrm⟩

end CountableSkeleton

end PricedGrammars
