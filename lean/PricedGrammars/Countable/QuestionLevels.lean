/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.CodedHypothesisRefutation
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Computability.SemicomputableLevels
import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Countable.EnumeratedPricingOutput
import PricedGrammars.Countable.EnumeratedProductivity
import PricedGrammars.Countable.EnumeratedTreeTotal
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.HypothesisLevels
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The levels of the questions on a presented skeleton, charge, share vector and law

For a presented family of skeletons, with charges, shares and laws whose rows are computable, each
question of the pricing is a predicate of the parameter: does every rule have a finite derivation,
does the law finish, is the share profile exact, is the expected size finite. This file places each
at a level of the arithmetical hierarchy. The first three are `Π⁰₂`:
each says that a value read from above lies below a value read from below, or that a recursively
enumerable event happens at every rule. Finiteness of an expected charge at one rule is `Σ⁰₂`, so at
every rule it is `Π⁰₃`; where one rule, the start, reaches every rule and the law is strictly
positive, finite at every rule is finite at the start, and the level is again `Σ⁰₂`.

## Main results

* `EnumeratedPresentation.isPi_two_productive` — "every rule is productive".
* `EnumeratedPresentation.isPi_two_isFinishing`,
  `EnumeratedPresentation.isPi_two_extinctionVector_eq_one` — "the law finishes from every rule",
  "from this rule".
* `EnumeratedPresentation.isPi_two_isFinishing_rootChoiceLaw` — "the root-choice law of the share
  profile finishes", a sufficient test for exactness that needs no solved charge.
* `EnumeratedPresentation.isPi_two_isExactProfile`,
  `EnumeratedPresentation.isPi_two_harmonicPart_eq_zero` — "every rule is productive and the share
  profile is exact", "… and the harmonic part is zero at this rule", under a charge floor.
* `EnumeratedPresentation.isPi_one_chargedLfp_eq_top` — "the least solution of the pricing is
  infinite at this rule", under a charge floor, at unnormalised shares of share scale at most one.
* `EnumeratedPresentation.isSigma_two_expectedCharge_ne_top`,
  `EnumeratedPresentation.isPi_three_hasFiniteExpectedCharge`,
  `EnumeratedPresentation.isPi_three_hasFiniteExpectedSize`,
  `EnumeratedPresentation.isPi_three_isSafeLaw` — finiteness at one rule and at every rule.
* `EnumeratedPresentation.isSigma_two_hasFiniteExpectedCharge_of_reach`,
  `EnumeratedPresentation.isSigma_two_hasFiniteExpectedSize_of_reach`,
  `EnumeratedPresentation.isSigma_two_isSafeLaw_of_reach` — finiteness at every rule, at strictly
  positive laws, and "the law is safe", where the start reaches every rule.

## Modeling decisions

* **Enumerated presentations**: a rule may have infinitely many productions. A computable
  presentation is one of them (`ComputablePresentation.toEnumeratedPresentation`).
* **The start is a computable function of the parameter**, and that it reaches every rule is a
  hypothesis on the family, not part of the question.
* **That every rule is productive is part of the question** where exactness needs it: productivity
  is `Π⁰₂` itself, so asking for it does not raise the level.
* **A floor on the charge** is assumed for exactness, and it need not be known: the proof tries
  every candidate.

## Scope

* Upper bounds. That the levels are attained, with the start reaching every rule, is shown in
  `PricedGrammars.Witness.CountableSizeLevelWitness` and
  `PricedGrammars.Witness.CountableQuestionLevelWitness`; that finiteness at every rule rises to
  `Π⁰₃` where no rule reaches every rule, or where a production has probability zero, in
  `PricedGrammars.Witness.CountableSizeUnionWitness` and
  `PricedGrammars.Witness.CountableZeroPassLevelWitness`.
* Uniqueness of the solved charge, and exactness and the infinite least solution without a charge
  floor, are placed in `PricedGrammars.Countable.ExactnessLevels`. There the levels are higher.

## Tags

countable skeleton, computable presentation, arithmetical hierarchy, finishing, exactness,
expected size
-/

@[expose] public section

open ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Exactness at one rule is that the expected charge reaches the solved charge there**: on a
productive skeleton, at a share profile, with the positive rule floor (`Σ_p m_p/γ(p)` finite at
every rule). -/
theorem harmonicPart_eq_zero_iff_le_expectedCharge {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive)
    (hs : G.IsShareProfile m) (hf : G.HasPositiveRuleFloor γ m) (R : V) :
    G.harmonicPart γ m (G.chargedLfp γ m) R = 0 ↔
      G.chargedLfp γ m R ≤ G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R := by
  have hx := isSolvedCharge_chargedLfp hG hs.isUnnormalizedShares hf
  have hadd : G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R +
      G.harmonicPart γ m (G.chargedLfp γ m) R = G.chargedLfp γ m R :=
    congrFun (hx.expectedCharge_add_harmonicPart hs.isClosedShareProfile) R
  have hfin := hx.ne_top R
  constructor
  · intro h
    rw [h, add_zero] at hadd
    exact hadd.ge
  · intro h
    nth_rw 1 [← hadd] at h
    rw [← hadd] at hfin
    exact le_antisymm ((ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.1 hfin).1).1
      (h.trans_eq (add_zero _).symm)) bot_le

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

section Enumerated

variable (E : EnumeratedPresentation G)

include E

/-- **"Every rule is productive" is `Π⁰₂`** on every enumerated presentation. -/
theorem EnumeratedPresentation.isPi_two_productive : IsPi 2 fun a ↦ (G a).Productive :=
  IsSigma.forall (p := fun a R ↦ (G a).IsProductive R) (isSigma_one_iff.2 E.rePred_isProductive)

/-- **"The law finishes from every rule" is `Π⁰₂`** for laws with computable rows. -/
theorem EnumeratedPresentation.isPi_two_isFinishing {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 2 fun a ↦ (G a).IsFinishing (Q a).rows := by
  refine (ENNReal.IsUpperSemicomputable.isPi_two_forall_le (y := fun _ : α × V ↦ (1 : ℝ≥0∞))
    (by simpa using (ENNReal.isComputable_ofFracCode (ι := α × V)
      (Computable.const (FracCode.ofNat 1))).2)
    (E.isLowerSemicomputable_extinctionVector hQ)).of_eq fun a ↦ ?_
  exact ⟨fun h ↦ le_antisymm (extinctionVector_le_one (Q a)) h, fun h R ↦ (congrFun h R).ge⟩

/-- **"The law finishes from this rule" is `Π⁰₂`**, jointly in the parameter and the rule, for laws
with computable rows. -/
theorem EnumeratedPresentation.isPi_two_extinctionVector_eq_one {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 2 fun x : α × V ↦ (G x.1).extinctionVector (Q x.1).rows x.2 = 1 := by
  refine (ENNReal.IsUpperSemicomputable.isPi_two_forall_le
    (y := fun _ : (α × V) × Unit ↦ (1 : ℝ≥0∞))
    (by simpa using (ENNReal.isComputable_ofFracCode (ι := (α × V) × Unit)
      (Computable.const (FracCode.ofNat 1))).2)
    ((E.isLowerSemicomputable_extinctionVector hQ).comp Computable.fst)).of_eq fun x ↦ ?_
  exact ⟨fun h ↦ le_antisymm (extinctionVector_le_one (Q x.1) x.2) (h ()), fun h _ ↦ h.ge⟩

/-- **"The root-choice law of the share profile finishes" is `Π⁰₂`** for computable share profiles.
-/
theorem EnumeratedPresentation.isPi_two_isFinishing_rootChoiceLaw
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) :
    IsPi 2 fun a ↦ (G a).IsFinishing (hs a).rootChoiceLaw.rows :=
  E.isPi_two_isFinishing (Q := fun a ↦ (hs a).rootChoiceLaw) hm

/-- The unit charge is a computable row of every enumerated presentation. -/
theorem EnumeratedPresentation.isComputableRow_unitCharge :
    E.IsComputableRow fun a R p ↦ ((G a).unitCharge R p : ℝ≥0∞) :=
  ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp [unitCharge]⟩

variable {γ : ∀ a R, (G a).Production R → ℝ≥0}

/-- **"The expected charge is finite at this rule" is `Σ⁰₂`**, jointly in the parameter and the
rule, for a computable charge and computable rows. -/
theorem EnumeratedPresentation.isSigma_two_expectedCharge_ne_top
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hQ : E.IsComputableRow Q) :
    IsSigma 2 fun x : α × V ↦ (G x.1).expectedCharge (γ x.1) (Q x.1) x.2 ≠ ⊤ :=
  (E.isLowerSemicomputable_expectedCharge hγ hQ).isSigma_two_ne_top

/-- **"The expected charge is finite at every rule" is `Π⁰₃`** on every enumerated presentation, for
a computable charge and computable rows. -/
theorem EnumeratedPresentation.isPi_three_hasFiniteExpectedCharge
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hQ : E.IsComputableRow Q) :
    IsPi 3 fun a ↦ (G a).HasFiniteExpectedCharge (γ a) (Q a) :=
  (E.isSigma_two_expectedCharge_ne_top hγ hQ).forall

/-- **Finite expected charge at every rule is `Σ⁰₂` where the start reaches every rule**, at
strictly positive laws. Here the charge, the rows of the law and the start are computable. -/
theorem EnumeratedPresentation.isSigma_two_hasFiniteExpectedCharge_of_reach
    {Q : ∀ a, (G a).ProperLaw} (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) (hpos : ∀ a, IsPositiveLaw (Q a))
    {S : α → V} (hS : Computable S) (hreach : ∀ a R, (G a).Reach (S a) R) :
    IsSigma 2 fun a ↦ (G a).HasFiniteExpectedCharge (γ a) (Q a).rows :=
  ((E.isSigma_two_expectedCharge_ne_top hγ hQ).comp (Computable.id.pair hS)).of_eq fun a ↦
    (hasFiniteExpectedCharge_iff_of_reach (γ a) (hpos a) (hreach a)).symm

/-- **"The expected size is finite at every rule" is `Π⁰₃`** for laws with computable rows. -/
theorem EnumeratedPresentation.isPi_three_hasFiniteExpectedSize {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 3 fun a ↦ (G a).HasFiniteExpectedSize (Q a).rows := by
  have h := E.isPi_three_hasFiniteExpectedCharge
    E.isComputableRow_unitCharge hQ
  simp only [HasFiniteExpectedCharge, expectedCharge_unitCharge] at h
  exact h

/-- **"The law is safe" is `Π⁰₃`** for laws with computable rows. -/
theorem EnumeratedPresentation.isPi_three_isSafeLaw {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) : IsPi 3 fun a ↦ (G a).IsSafeLaw (Q a) :=
  (E.isPi_one_forall_pos hQ).succ.succ.and
    (E.isPi_three_hasFiniteExpectedSize hQ)

/-- **Finite expected size at every rule is `Σ⁰₂` where the start reaches every rule**, at strictly
positive laws. Here the rows of the law and the start are computable. -/
theorem EnumeratedPresentation.isSigma_two_hasFiniteExpectedSize_of_reach
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    (hpos : ∀ a, IsPositiveLaw (Q a)) {S : α → V} (hS : Computable S)
    (hreach : ∀ a R, (G a).Reach (S a) R) :
    IsSigma 2 fun a ↦ (G a).HasFiniteExpectedSize (Q a).rows := by
  have h := E.isSigma_two_hasFiniteExpectedCharge_of_reach
    E.isComputableRow_unitCharge hQ hpos hS hreach
  simp only [HasFiniteExpectedCharge, expectedCharge_unitCharge] at h
  exact h

/-- **"The law is safe" is `Σ⁰₂` where the start reaches every rule.** That the law is strictly
positive is part of the question. Here the rows of the law and the start are computable. -/
theorem EnumeratedPresentation.isSigma_two_isSafeLaw_of_reach
    {Q : ∀ a, (G a).ProperLaw} (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    {S : α → V} (hS : Computable S) (hreach : ∀ a R, (G a).Reach (S a) R) :
    IsSigma 2 fun a ↦ (G a).IsSafeLaw (Q a) := by
  have h := (E.isSigma_two_expectedCharge_ne_top
    E.isComputableRow_unitCharge hQ).comp
      (Computable.id.pair hS)
  simp only [id, expectedCharge_unitCharge] at h
  refine ((E.isPi_one_forall_pos
    hQ).isSigma_succ.and h).of_eq fun a ↦ and_congr_right fun hp ↦ ?_
  exact (hasFiniteExpectedSize_iff_of_reach hp (hreach a)).symm

/-- "The least solution of the pricing is at most the expected charge at its pricing output" is
`Π⁰₂` where a floor of the charge is given by a computable code. Here the charge and the share
profiles are computable. -/
theorem EnumeratedPresentation.isPi_two_chargedLfp_le_expectedCharge_of_floorCode
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) {cf : α → FracCode} (hcf : Computable cf)
    (hf : ∀ a, (G a).IsChargeFloorCode (γ a) (cf a)) :
    IsPi 2 fun x : α × V ↦ (G x.1).chargedLfp (γ x.1) (m x.1) x.2 ≤ (G x.1).expectedCharge (γ x.1)
      ((G x.1).pricingOutput (γ x.1) (m x.1) ((G x.1).chargedLfp (γ x.1) (m x.1))) x.2 := by
  have h1 : ∀ a R, (G a).shareScale (m a) R ≤ 1 := fun a R ↦ ((hs a).2 R).le
  have hone : (fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) =
      fun _ ↦ ENNReal.ofFracCode (FracCode.ofNat 1) := by
    funext q
    rw [(hs q.1).2 q.2, ENNReal.ofFracCode_ofNat, Nat.cast_one]
  have hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2 := by
    rw [hone]
    exact (ENNReal.isComputable_ofFracCode (ι := α × V) (Computable.const _)).2
  have hu := (E.isComputable_chargedLfp_of_isShareProfile hγ hm hs hcf (fun a ↦ (hf a).1)
    (fun a ↦ (hf a).2.1) fun a ↦ (hf a).2.2).2
  have hl := E.isLowerSemicomputable_expectedCharge_pricingOutput hγ hm
    (fun a ↦ (hs a).isUnnormalizedShares) hcf (fun a ↦ (hf a).1) (fun a ↦ (hf a).2.1)
    (fun a ↦ (hf a).2.2) h1 hus
  exact ((hu.comp (Computable.fst : Computable fun y : (α × V) × Unit ↦ y.1)).isPi_two_forall_le
    (hl.comp Computable.fst)).of_eq fun x ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- "The least solution of the pricing is at most the expected charge at its pricing output" is
`Π⁰₂` on every enumerated presentation, where the charge has a floor at every parameter. The floor
need not be known: every candidate `1/(k+1)` is tried, and one that is no floor is refuted in finite
time. No rule need be productive. Here the charge and the share profiles are computable. -/
theorem EnumeratedPresentation.isPi_two_chargedLfp_le_expectedCharge
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) (hf : ∀ a, (G a).HasChargeFloor (γ a)) :
    IsPi 2 fun x : α × V ↦ (G x.1).chargedLfp (γ x.1) (m x.1) x.2 ≤ (G x.1).expectedCharge (γ x.1)
      ((G x.1).pricingOutput (γ x.1) (m x.1) ((G x.1).chargedLfp (γ x.1) (m x.1))) x.2 := by
  let W : ∀ (a : α), (∀ R, (G a).Production R → ℝ≥0) → V → Prop := fun a g R ↦
    (G a).chargedLfp g (m a) R ≤
      (G a).expectedCharge g ((G a).pricingOutput g (m a) ((G a).chargedLfp g (m a))) R
  let E' : EnumeratedPresentation fun b : α × ℕ ↦ G b.1 := E.comp Computable.fst
  let cf : ℕ → FracCode := fun k ↦ some (1, k)
  have hcfv : ∀ k, ENNReal.ofFracCode (cf k) = ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦ by
    simp [cf, ENNReal.ofFracCode_some]
  have hcf : Computable cf := Computable.option_some.comp
    ((Computable.const 1).pair Computable.id)
  let γ' : ∀ (b : α × ℕ) R, (G b.1).Production R → ℝ≥0 := fun b R p ↦
    max (γ b.1 R p) (ENNReal.ofFracCode (cf b.2)).toNNReal
  have hcft : ∀ k, ENNReal.ofFracCode (cf k) ≠ ⊤ := fun k ↦ by simp [hcfv]
  have hcf0 : ∀ k, ENNReal.ofFracCode (cf k) ≠ 0 := fun k ↦ by
    rw [hcfv]; exact ENNReal.inv_ne_zero.2 (by simp)
  have hγ'v : ∀ b R p, (γ' b R p : ℝ≥0∞) =
      max (γ b.1 R p : ℝ≥0∞) (ENNReal.ofFracCode (cf b.2)) := fun b R p ↦ by
    simp only [γ', ENNReal.coe_max, ENNReal.coe_toNNReal (hcft b.2)]
  have hγ' : E'.IsComputableRow fun b R p ↦ (γ' b R p : ℝ≥0∞) := by
    obtain ⟨c, hc, h⟩ := hγ
    refine ⟨fun b y ↦ FracCode.max (c b.1 y) (cf b.2), (FracCode.primrec₂_max.to_comp.comp
      (hc.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hcf.comp (Computable.snd.comp Computable.fst))).to₂, fun b R p ↦ ?_⟩
    change (γ' b R p : ℝ≥0∞) = _
    have hb : (γ b.1 R p : ℝ≥0∞) = ENNReal.ofFracCode (c b.1 (R, E.prodEquiv b.1 R p)) := h b.1 R p
    rw [hγ'v, hb, ← ENNReal.ofFracCode_max]
    rfl
  have hm' : E'.IsComputableRow fun b ↦ m b.1 := by
    obtain ⟨c, hc, h⟩ := hm
    exact ⟨fun b ↦ c b.1, (hc.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂,
      fun b R p ↦ h b.1 R p⟩
  have h2 := E'.isPi_two_chargedLfp_le_expectedCharge_of_floorCode hγ' hm'
    (fun b ↦ hs b.1) (hcf.comp Computable.snd) fun b ↦ ⟨hcf0 _, hcft _, fun R p ↦ by
      rw [hγ'v]; exact le_max_right _ _⟩
  have h3 : IsSigma 1 fun x : α × FracCode ↦ ¬ (G x.1).IsChargeFloorCode (γ x.1) x.2 :=
    isSigma_one_iff.2 (E.rePred_not_isChargeFloorCode hγ)
  refine (IsPi.forall (p := fun (x : α × V) (k : ℕ) ↦
    ¬ (G x.1).IsChargeFloorCode (γ x.1) (cf k) ∨ W x.1 (γ' (x.1, k)) x.2)
    (((h3.comp (f := fun y : (α × V) × ℕ ↦ (y.1.1, cf y.2))
      ((Computable.fst.comp Computable.fst).pair (hcf.comp Computable.snd))).isPi_succ).or
      (h2.comp (f := fun y : (α × V) × ℕ ↦ ((y.1.1, y.2), y.1.2))
        (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
          (Computable.snd.comp Computable.fst))))).of_eq fun x ↦ ?_
  have key : ∀ k, (G x.1).IsChargeFloorCode (γ x.1) (cf k) → γ' (x.1, k) = γ x.1 := fun k hk ↦ by
    funext R p
    refine max_eq_left ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hcft k)]
    exact hk.2.2 R p
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨c, hc, hle⟩ := hf x.1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    have hfl : (G x.1).IsChargeFloorCode (γ x.1) (cf k) := ⟨hcf0 k, hcft k, fun R p ↦ by
      refine le_trans ?_ (ENNReal.coe_le_coe.2 (hle R p))
      have := ENNReal.coe_le_coe.2 hk.le
      rw [hcfv]
      simpa using this⟩
    have := (h k).resolve_left (not_not.2 hfl)
    rw [key k hfl] at this
    exact this
  · by_cases hk : (G x.1).IsChargeFloorCode (γ x.1) (cf k)
    · right
      rw [key k hk]
      exact h
    · exact Or.inl hk

/-- **"Every rule is productive and the harmonic part is zero at this rule" is `Π⁰₂`** on every
enumerated presentation, jointly in the parameter and the rule, where the charge has a floor at
every parameter; the floor need not be known. Here the charge and the share profiles are computable.
-/
theorem EnumeratedPresentation.isPi_two_harmonicPart_eq_zero
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) (hf : ∀ a, (G a).HasChargeFloor (γ a)) :
    IsPi 2 fun x : α × V ↦ (G x.1).Productive ∧
      (G x.1).harmonicPart (γ x.1) (m x.1) ((G x.1).chargedLfp (γ x.1) (m x.1)) x.2 = 0 :=
  ((E.isPi_two_productive.comp Computable.fst).and
    (E.isPi_two_chargedLfp_le_expectedCharge hγ hm hs hf)).of_eq fun x ↦ and_congr_right fun hG ↦
      (harmonicPart_eq_zero_iff_le_expectedCharge hG (hs x.1)
        ((hf x.1).hasPerRuleChargeFloor.hasPositiveRuleFloor
          fun R ↦ (((hs x.1).2 R).le.trans_lt ENNReal.one_lt_top).ne) x.2).symm

/-- **"Every rule is productive and the share profile is exact" is `Π⁰₂`** on every enumerated
presentation, where the charge has a floor at every parameter. Here the charge and the share
profiles are computable. -/
theorem EnumeratedPresentation.isPi_two_isExactProfile
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) (hf : ∀ a, (G a).HasChargeFloor (γ a)) :
    IsPi 2 fun a ↦ (G a).Productive ∧ (G a).IsExactProfile (γ a) (m a) :=
  (E.isPi_two_productive.and (IsPi.forall (p := fun a R ↦ (G a).chargedLfp (γ a) (m a) R ≤
    (G a).expectedCharge (γ a) ((G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a))) R)
      (E.isPi_two_chargedLfp_le_expectedCharge hγ hm hs hf))).of_eq fun a ↦
    and_congr_right fun hG ↦ by
      rw [IsExactProfile, IsExactAt, funext_iff]
      exact forall_congr' fun R ↦ (harmonicPart_eq_zero_iff_le_expectedCharge hG (hs a)
        ((hf a).hasPerRuleChargeFloor.hasPositiveRuleFloor
          fun R ↦ (((hs a).2 R).le.trans_lt ENNReal.one_lt_top).ne) R).symm

/-- **"The least solution of the pricing is infinite at this rule" is `Π⁰₁`** on every enumerated
presentation, under a charge floor and at positive finite shares of sum at most one at every rule:
it says that the rule has no finite derivation. -/
theorem EnumeratedPresentation.isPi_one_chargedLfp_eq_top
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hf : ∀ a, (G a).HasChargeFloor (γ a)) (h1 : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    IsPi 1 fun x : α × V ↦ (G x.1).chargedLfp (γ x.1) (m x.1) x.2 = ⊤ :=
  isPi_one_iff.2 <| E.rePred_isProductive.of_eq fun x ↦ by
    rw [chargedLfp_eq_top_iff_not_isProductive (hm x.1) (hf x.1) (h1 x.1), not_not]

end Enumerated

end CountableSkeleton

end PricedGrammars
