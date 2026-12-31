/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ThirdDifferenceChain
public import PricedGrammars.Witness.CountableLongWalksWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Two productions at every rule, and a solved charge that is not analytic in the shares

A chain of rules, each with two productions at equal shares: one references the next rule of the
chain, the other the middle of a walk of its own. The charge is one on the chain and inside the
walks, `8Nₙ²` at the rule `0` of the `n`-th walk and `4Nₙ²` from its rule `2Nₙ` on. The walks are
those of `CountableSkeleton.LongWalksWitness.walk`, with the parameters `Nₙ`. When the shares inside
the walks change to `(1 ± t)/2`, each walk's solved charge is analytic in `t` at zero, and for
parameters that grow fast enough the solved charge of the first rule of the chain is not.

## Main definitions

* `CountableSkeleton.WalkChainWitness.chain`, `CountableSkeleton.WalkChainWitness.chainCharge`,
  `CountableSkeleton.WalkChainWitness.chainShares` — the chain over the walks, its charge and its
  shares.
* `CountableSkeleton.WalkChainWitness.shareChange` — the relative change of the shares: zero on the
  chain, `1` up and `-1` down a walk.

## Main results

* `CountableSkeleton.WalkChainWitness.exists_chain_not_analyticAt_chargedLfp` — for some parameters
  `Nₙ ≥ 1` the least fixed point of the chain over the walks, read at its first rule, is not
  analytic at zero along the change `shareChange` of the shares.
* `CountableSkeleton.WalkChainWitness.exists_not_analyticAt_chargedLfp_of_two_productions` — with
  two productions at every rule, at most one reference per production and a charge at least one, a
  solved charge that is not analytic along a bounded change of the shares through share profiles.

## Modeling decisions

* The rules are `inl n`, the chain, and `inr (n, i)`, the rule `i` of the `n`-th walk.
* The quantity followed is the reciprocal `1/(1 + x)`, `x` the solved charge of a rule.

## Scope

The parameters are shown to exist and are not computed.

## Tags

witness, countable skeleton, finitely many productions, solved charge, share profile, real-analytic
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkChainWitness

open LongWalksWitness

/-- **The chain over the walks**: the rule `inl n` references the middle `Nₙ` of the `n`-th walk or
the rule `inl (n + 1)`; the rule `inr (n, i)` is the rule `i` of the walk with parameter `Nₙ`. -/
abbrev chain (N : ℕ → ℕ) : CountableSkeleton (ℕ ⊕ ℕ × ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R (b : Bool) := match R with
    | .inl n => Finsupp.single (if b then .inr (n, N n) else .inl (n + 1)) 1
    | .inr (n, i) => if 0 < i ∧ i < 2 * N n then
        Finsupp.single (.inr (n, if b then i + 1 else i - 1)) 1 else 0

/-- The charge over the walks: one on the chain, and each walk's own. -/
def chainCharge (N : ℕ → ℕ) : ∀ R, (chain N).Production R → ℝ≥0
  | .inl _, _ => 1
  | .inr (n, i), b => walkCharge (N n) i b

/-- The shares over the walks: one half each on the chain, and each walk's own. -/
def chainShares (N : ℕ → ℕ) (t : ℝ) : ∀ R, (chain N).Production R → ℝ≥0∞
  | .inl _, _ => 2⁻¹
  | .inr (n, i), b => walkShares (N n) t i b

theorem isShareProfile_chainShares (N : ℕ → ℕ) {t : ℝ} (ht : |t| < 1) :
    (chain N).IsShareProfile (chainShares N t) := by
  constructor
  · rintro (n | ⟨n, i⟩) p
    · exact ⟨ENNReal.inv_pos.2 ENNReal.ofNat_ne_top, ENNReal.inv_ne_top.2 two_ne_zero⟩
    · exact (isShareProfile_walkShares (N n) ht).1 i p
  · rintro (n | ⟨n, i⟩)
    · change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
      rw [tsum_bool, ENNReal.inv_two_add_inv_two]
    · exact (isShareProfile_walkShares (N n) ht).2 i

theorem one_le_chainCharge {N : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) :
    ∀ R (p : (chain N).Production R), 1 ≤ chainCharge N R p := by
  rintro (n | ⟨n, i⟩) p
  · exact le_rfl
  · exact one_le_walkCharge (hN n) i p

theorem phi_inl (N : ℕ → ℕ) (t : ℝ) (y : ℕ ⊕ ℕ × ℕ → ℝ≥0∞) (n : ℕ) :
    (chain N).chargedPhiAtShares (chainCharge N) (chainShares N t) y (.inl n) =
      (2⁻¹ * (1 + y (.inr (n, N n)))⁻¹ + 2⁻¹ * (1 + y (.inl (n + 1)))⁻¹)⁻¹ := by
  have h : ∀ b : Bool, (chain N).prodCharge (chainCharge N) y (R := .inl n) b =
      1 + y (if b then .inr (n, N n) else .inl (n + 1)) := fun b => by
    have hm : (chain N).mult (.inl n) b =
        Finsupp.single (if b then .inr (n, N n) else .inl (n + 1)) 1 := rfl
    rw [prodCharge_eq_tsum, hm,
      tsum_eq_single (if b then .inr (n, N n) else .inl (n + 1)) fun S hS => by
        rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul]]
    simp [chainCharge]
  rw [chargedPhiAtShares_apply]
  refine congrArg _ ((tsum_bool _).trans ((add_comm _ _).trans ?_))
  rw [h, h, div_eq_mul_inv, div_eq_mul_inv]
  rfl

theorem phi_inr (N : ℕ → ℕ) (t : ℝ) (y : ℕ ⊕ ℕ × ℕ → ℝ≥0∞) (n i : ℕ) :
    (chain N).chargedPhiAtShares (chainCharge N) (chainShares N t) y (.inr (n, i)) =
      (walk (N n)).chargedPhiAtShares (walkCharge (N n)) (walkShares (N n) t)
        (fun k => y (.inr (n, k))) i := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun b : Bool => ?_)
  have h : (chain N).prodCharge (chainCharge N) y (R := .inr (n, i)) b =
      (walk (N n)).prodCharge (walkCharge (N n)) (fun k => y (.inr (n, k))) (R := i) b := by
    rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hi : 0 < i ∧ i < 2 * N n
    · have h1 : (chain N).mult (.inr (n, i)) b =
          Finsupp.single (.inr (n, if b then i + 1 else i - 1)) 1 := if_pos hi
      have h2 : (walk (N n)).mult i b = Finsupp.single (if b then i + 1 else i - 1) 1 := if_pos hi
      rw [h1, h2, tsum_eq_single (.inr (n, if b then i + 1 else i - 1)) fun S hS => by
          rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul],
        tsum_eq_single (if b then i + 1 else i - 1) fun S hS => by
          rw [Finsupp.single_eq_of_ne hS, Nat.cast_zero, zero_mul],
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have h1 : (chain N).mult (.inr (n, i)) b = 0 := if_neg hi
      have h2 : (walk (N n)).mult i b = 0 := if_neg hi
      rw [h1, h2]
      simp
  rw [h]
  rfl

theorem productive_chain (N : ℕ → ℕ) : (chain N).Productive := by
  have hw : ∀ n i, (chain N).IsProductive (.inr (n, i)) := by
    intro n i
    induction i with
    | zero => exact .step (G := chain N) false fun S hS => by simp at hS
    | succ i ih =>
      refine .step (G := chain N) false fun S hS => ?_
      by_cases hi : 0 < i + 1 ∧ i + 1 < 2 * N n
      · have hm : (chain N).mult (.inr (n, i + 1)) false =
            Finsupp.single (.inr (n, i)) 1 := if_pos hi
        rw [hm, Finsupp.single_apply_ne_zero] at hS
        exact hS.1 ▸ ih
      · have hm : (chain N).mult (.inr (n, i + 1)) false = 0 := if_neg hi
        rw [hm] at hS
        exact absurd rfl hS
  rintro (n | ⟨n, i⟩)
  · refine .step (G := chain N) true fun S hS => ?_
    have hm : (chain N).mult (.inl n) true = Finsupp.single (.inr (n, N n)) 1 := rfl
    rw [hm, Finsupp.single_apply_ne_zero] at hS
    exact hS.1 ▸ hw n (N n)
  · exact hw n i

/-- The solved charge of the chain over the walks. -/
def chainSolved (N : ℕ → ℕ) (t : ℝ) : ℕ ⊕ ℕ × ℕ → ℝ≥0∞ :=
  (chain N).chargedLfp (chainCharge N) (chainShares N t)

theorem isSolvedCharge_chainSolved {N : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) {t : ℝ} (ht : |t| < 1) :
    (chain N).IsSolvedCharge (chainCharge N) (chainShares N t) (chainSolved N t) :=
  have hf : (chain N).HasChargeFloor (chainCharge N) := ⟨1, one_pos, one_le_chainCharge hN⟩
  isSolvedCharge_chargedLfp (productive_chain N) (isShareProfile_chainShares N ht).1
    (hf.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
      (isShareProfile_chainShares N ht))

/-- **Each walk keeps its own solved charge**, for parameters `Nₙ ≥ 1` and `|t| < 1`. -/
theorem chainSolved_inr {N : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) {t : ℝ} (ht : |t| < 1) (n i : ℕ) :
    chainSolved N t (.inr (n, i)) = walkSolved (N n) t i := by
  have hs := isSolvedCharge_chainSolved hN ht
  have h : (walk (N n)).IsSolvedCharge (walkCharge (N n)) (walkShares (N n) t)
      fun k => chainSolved N t (.inr (n, k)) :=
    ⟨fun k => hs.pos _, fun k => hs.ne_top _, funext fun k => by
      rw [← phi_inr]
      exact congrFun hs.fixed _⟩
  exact congrFun (eq_chargedLfp_of_hasChargeFloor (hasChargeFloor_walkCharge (hN n))
    (fun R => ((isShareProfile_walkShares (N n) ht).2 R).le) h) i

/-- The reciprocal `1/(1 + x)`, `x` the solved charge of the `n`-th rule of the chain. -/
def chainVoltage (N : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ := ((1 + chainSolved N t (.inl n))⁻¹).toReal

/-- **The recursion along the chain**, for parameters `Nₙ ≥ 1` and `|t| < 1`. -/
theorem chainVoltage_spec {N : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    0 ≤ chainVoltage N n t ∧ chainVoltage N n t ≤ 1 ∧
      chainVoltage N n t = chainStep (walkVoltage (N n) t) (chainVoltage N (n + 1) t) := by
  have hs := isSolvedCharge_chainSolved hN ht
  have hinv : ∀ x : ℝ≥0∞, (1 + x)⁻¹ ≠ ⊤ := fun x => ENNReal.inv_ne_top.2 (by simp)
  refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one ?_, ?_⟩
  · rw [ENNReal.ofReal_one, ENNReal.inv_le_one]
    exact le_self_add
  · have hw0 : 0 < walkVoltage (N n) t := by
      rw [walkVoltage, if_pos (hN n)]
      exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.2
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, walkSolved_ne_top (hN n) ht _⟩)) (hinv _)
    have hy0 : 0 ≤ chainVoltage N (n + 1) t := ENNReal.toReal_nonneg
    have hfix : (chainSolved N t (.inl n)).toReal =
        ((walkVoltage (N n) t + chainVoltage N (n + 1) t) / 2)⁻¹ := by
      have h1 := congrFun hs.fixed (.inl n)
      rw [phi_inl, chainSolved_inr hN ht] at h1
      rw [← h1, ENNReal.toReal_inv, ENNReal.toReal_add
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (hinv _))
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (hinv _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul, walkVoltage, if_pos (hN n), chainVoltage, ENNReal.toReal_inv 2,
        ENNReal.toReal_ofNat]
      congr 1
      ring
    rw [chainVoltage, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top (hs.ne_top _),
      ENNReal.toReal_one, hfix, chainStep]
    have : walkVoltage (N n) t + chainVoltage N (n + 1) t ≠ 0 := by linarith
    have : 2 + walkVoltage (N n) t + chainVoltage N (n + 1) t ≠ 0 := by linarith
    field_simp
    ring

/-- **The relative change of the shares**: zero on the chain, `1` up and `-1` down a walk. -/
def shareChange (N : ℕ → ℕ) : lp (fun _ : Σ R, (chain N).Production R => ℝ) ∞ :=
  ⟨fun q => match q with
    | ⟨.inl _, _⟩ => 0
    | ⟨.inr _, b⟩ => if (b : Bool) then 1 else -1, memℓp_infty ⟨1, by
    rintro _ ⟨⟨_ | _, b⟩, rfl⟩
    · simp
    · dsimp only
      split_ifs <;> simp⟩⟩

theorem chainShares_eq_scaledShares (N : ℕ → ℕ) (t : ℝ) :
    chainShares N t = scaledShares (chainShares N 0) (t • shareChange N) := by
  funext R p
  rcases R with n | ⟨n, i⟩
  · change (2⁻¹ : ℝ≥0∞) = 2⁻¹ * ENNReal.ofReal (1 + t * 0)
    rw [mul_zero, add_zero, ENNReal.ofReal_one, mul_one]
  · exact congrFun (congrFun (walkShares_eq_scaledShares (N n) t) i) p

theorem refsBoundedBy_chain (N : ℕ → ℕ) : (chain N).RefsBoundedBy 1 := by
  rintro (n | ⟨n, i⟩) p
  · change (Finsupp.single _ 1).degree ≤ 1
    simp
  · change (if _ then Finsupp.single _ 1 else 0 : ℕ ⊕ ℕ × ℕ →₀ ℕ).degree ≤ 1
    split_ifs <;> simp

/-- **The least fixed point of the chain over the walks need not be analytic in the shares.** For
some parameters `Nₙ ≥ 1` the chain over the walks is productive, with exactly two productions at
every rule, at most one reference per production and a charge at least one; the shares at `t` are
the shares at zero times `1 + t·η`, `η` the relative change `shareChange` (zero on the chain, `1` up
and `-1` down a walk), at every real `t`; for `|t| < 1` they are a share profile whose least fixed
point is a solved charge; and the least fixed point at the first rule of the chain is not a
real-analytic function of `t` at zero, nor of the relative change of the shares, a bounded family on
the productions. -/
theorem exists_chain_not_analyticAt_chargedLfp :
    ∃ N : ℕ → ℕ, (∀ n, 1 ≤ N n) ∧ (chain N).HasFiniteProductions ∧
      (∀ R, Nat.card ((chain N).Production R) = 2) ∧ (chain N).Productive ∧
      (chain N).RefsBoundedBy 1 ∧ (∀ R p, 1 ≤ chainCharge N R p) ∧
      (∀ t : ℝ, chainShares N t = scaledShares (chainShares N 0) (t • shareChange N)) ∧
      (∀ t : ℝ, |t| < 1 →
        (chain N).IsShareProfile (scaledShares (chainShares N 0) (t • shareChange N)) ∧
        (chain N).IsSolvedCharge (chainCharge N)
          (scaledShares (chainShares N 0) (t • shareChange N))
          ((chain N).chargedLfp (chainCharge N)
            (scaledShares (chainShares N 0) (t • shareChange N)))) ∧
      ¬ AnalyticAt ℝ (fun t : ℝ => ((chain N).chargedLfp (chainCharge N)
        (scaledShares (chainShares N 0) (t • shareChange N)) (.inl 0)).toReal) 0 ∧
      ¬ AnalyticAt ℝ (fun k : lp (fun _ : Σ R, (chain N).Production R => ℝ) ∞ =>
        ((chain N).chargedLfp (chainCharge N)
          (scaledShares (chainShares N 0) k) (.inl 0)).toReal) 0 := by
  obtain ⟨N, hN100, hN⟩ := exists_not_analyticAt_chain analyticAt_walkVoltage
    (fun N _ t _ => walkVoltage_nonneg N t)
    (fun N h t ht => walkVoltage_le (by omega) ht)
    (fun N h => by
      have : (100 : ℝ) ≤ N := by exact_mod_cast h
      exact le_walkVoltage (by omega) le_rfl (by rw [div_lt_one (by linarith)]; linarith))
    (fun N h => by
      have h' : (100 : ℝ) ≤ N := by exact_mod_cast h
      have h0 : 0 < 31 / (N : ℝ) := by positivity
      exact le_walkVoltage (by omega) (by linarith)
        (by rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith))
    (fun N h => walkVoltage_zero_le (by omega))
  have hN1 : ∀ n, 1 ≤ N n := fun n => le_trans (by norm_num) (hN100 n)
  have hline : ¬ AnalyticAt ℝ (fun t : ℝ => ((chain N).chargedLfp (chainCharge N)
      (scaledShares (chainShares N 0) (t • shareChange N)) (.inl 0)).toReal) 0 := by
    intro h
    refine hN (chainVoltage N) (fun n t ht => chainVoltage_spec hN1 n ht) ?_
    have h4 := (analyticAt_const (v := (1 : ℝ))).add h
    refine (h4.inv (ne_of_gt (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg))).congr ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (gt_mem_nhds one_pos)] with t ht
    change (1 + ((chain N).chargedLfp (chainCharge N)
      (scaledShares (chainShares N 0) (t • shareChange N)) (.inl 0)).toReal)⁻¹ = _
    rw [← chainShares_eq_scaledShares, chainVoltage, ENNReal.toReal_inv,
      ENNReal.toReal_add ENNReal.one_ne_top ((isSolvedCharge_chainSolved hN1 ht).ne_top _),
      ENNReal.toReal_one]
    rfl
  refine ⟨N, hN1, fun _ => inferInstanceAs (Finite Bool), fun _ => ?_, productive_chain N,
    refsBoundedBy_chain N, one_le_chainCharge hN1, chainShares_eq_scaledShares N,
    fun t ht => ?_, hline, fun h => hline ?_⟩
  · change Nat.card Bool = 2
    simp
  · rw [← chainShares_eq_scaledShares]
    exact ⟨isShareProfile_chainShares N ht, isSolvedCharge_chainSolved hN1 ht⟩
  · have h2 : AnalyticAt ℝ (fun t : ℝ => t • shareChange N) 0 := analyticAt_id.smul analyticAt_const
    have h3 := AnalyticAt.comp_of_eq
      (g := fun k : lp (fun _ : Σ R, (chain N).Production R => ℝ) ∞ =>
        ((chain N).chargedLfp (chainCharge N) (scaledShares (chainShares N 0) k) (.inl 0)).toReal)
      h h2 (zero_smul _ _)
    exact h3

/-- **A solved charge that is not analytic in the shares, with two productions at every rule.**
There are a productive skeleton on countably many rules with exactly two productions at every rule
and at most one reference per production, a charge at least one, a share profile `m`, a table `η`
bounded over the productions, and a rule, such that the shares `m·(1 + t·η)` are a share profile
with a solved least fixed point at every `t` in `(-1, 1)`, and the least fixed point at the rule is
not a real-analytic function of `t` at zero; so neither is it one of the relative change of the
shares, a bounded family on the productions. -/
theorem exists_not_analyticAt_chargedLfp_of_two_productions :
    ∃ (G : CountableSkeleton.{0, 0} (ℕ ⊕ ℕ × ℕ)) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (η : lp (fun _ : Σ R, G.Production R => ℝ) ∞)
      (R₀ : ℕ ⊕ ℕ × ℕ), G.HasFiniteProductions ∧ (∀ R, Nat.card (G.Production R) = 2) ∧
      G.Productive ∧ G.RefsBoundedBy 1 ∧ (∀ R p, 1 ≤ γ R p) ∧ G.IsShareProfile m ∧
      (∀ t : ℝ, |t| < 1 → G.IsShareProfile (scaledShares m (t • η)) ∧
        G.IsSolvedCharge γ (scaledShares m (t • η)) (G.chargedLfp γ (scaledShares m (t • η)))) ∧
      ¬ AnalyticAt ℝ (fun t : ℝ => (G.chargedLfp γ (scaledShares m (t • η)) R₀).toReal) 0 ∧
      ¬ AnalyticAt ℝ (fun k : lp (fun _ : Σ R, G.Production R => ℝ) ∞ =>
        (G.chargedLfp γ (scaledShares m k) R₀).toReal) 0 := by
  obtain ⟨N, -, hfin, htwo, hprod, href, hγ, -, ht, hline, hlp⟩ :=
    exists_chain_not_analyticAt_chargedLfp
  exact ⟨chain N, chainCharge N, chainShares N 0, shareChange N, .inl 0, hfin, htwo, hprod, href,
    hγ, isShareProfile_chainShares N (by simp), ht, hline, hlp⟩

end WalkChainWitness

end CountableSkeleton

end PricedGrammars
