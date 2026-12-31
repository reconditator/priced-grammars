/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationRescaled
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FixedPointZeroShares

/-!
# The survivors of the rule truncation

For an indexing `e : V → ℕ` of the rules, the survivors of the rule truncation at level `N` are, at
a rule of index at most `N`, the productions none of whose references has index above `N`, and at a
rule of index above `N`, no production. They increase with `N` and exhaust every rule's productions
on every countable skeleton. The rescaled cut at the survivors (their kept shares divided by their
share scale) is the rule truncation that holds the rules of index above `N` at `⊤`, read at the
shares divided by the survivors' share scale: the two operators agree at every vector. Under a
charge floor, at shares that sum to one at every rule, zero shares allowed, it converges to the
least fixed point at every rule, on every countable skeleton, productive or not.

## Main definitions

* `CountableSkeleton.truncationSurvivors` — the survivors of the rule truncation at level `N`.

## Main results

* `CountableSkeleton.truncationSurvivors_mono`,
  `CountableSkeleton.exists_mem_truncationSurvivors` — the survivors increase with `N` and exhaust
  every rule's productions; no hypothesis.
* `CountableSkeleton.truncationKept_subset_truncationSurvivors` — at a rule of index at most `N`,
  the kept productions of the rule truncation (`CountableSkeleton.truncationKept`) survive.
* `CountableSkeleton.layerPhiAtShares_top_eq_chargedPhiAtShares_rescaled_truncationSurvivors`,
  `CountableSkeleton.chargedLfp_rescaled_truncationSurvivors_eq_lfp_layerPhiAtShares` — the
  layer operator at the shares divided by the survivors' share scale, with the rules of index
  above `N` held at `⊤`, is the charged operator at the survivors' rescaled kept shares, and the
  two least fixed points agree; no hypothesis.
* `CountableSkeleton.chargedLfp_rescaled_truncationSurvivors_eq_top` — a rule of index above `N`
  prices at `⊤`; no hypothesis.
* `CountableSkeleton.tendsto_chargedLfp_rescaled_truncationSurvivors` — under a charge floor, at
  shares that sum to one at every rule, zero shares allowed, the rescaled cut at the survivors
  converges to `Γ̄_m` at every rule.
* `CountableSkeleton.exists_chargedLfp_rescaled_truncationKept_ne_truncationSurvivors` — the
  rescaled cuts at the survivors and at the kept productions of the rule truncation differ at a
  rule productive within the first `N` rules, on a productive skeleton under a charge floor at a
  share profile.

## Modeling decisions

* **Any indexing.** `e` need not be injective. A production survives on its indices alone; the
  kept productions of the rule truncation also ask that every reference be productive within the
  first `N` rules, so they are fewer at a rule of index at most `N`, and at a rule of index above
  `N` they may be more (the survivors are none there).
* **The rule truncation at rescaled shares.** The layer operator reads every production at the
  share divided by the survivors' share scale; a production with a reference held at `⊤` has
  production charge `⊤` and leaves the harmonic sum, so only the survivors count. Shares are
  pricing coordinates; nothing here alters a probability row.
* **The convergence** is that of the rescaled rule cut along any increasing exhausting family of
  kept sets (`CountableSkeleton.tendsto_chargedLfp_rescaled_of_isClosedShareProfile`),
  which needs no productive skeleton.

## Scope

* Only the least fixed point is read at the survivors here, not the rows it prices.
* No rate of convergence is stated.
* The charge floor is needed for the convergence of the rescaled cut at the kept productions of
  the rule truncation, by the witness
  `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_truncationKept`;
  for the survivors
  it is needed too, on a grammar with a floor at every rule
  (`CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_survivors`).

## Tags

countable skeleton, rule truncation, survivors, rule cut, rescaled shares, least fixed point,
layer operator, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

variable (G : CountableSkeleton V) in
/-- **The survivors of the rule truncation** at level `N` for an indexing `e : V → ℕ`: at a rule
of index at most `N`, the productions none of whose references has index above `N`; at a rule of
index above `N`, no production. -/
def truncationSurvivors (e : V → ℕ) (N : ℕ) : ∀ R, Set (G.Production R) :=
  fun R => {p | e R ≤ N ∧ ∀ S, G.mult R p S ≠ 0 → e S ≤ N}

variable {G : CountableSkeleton V} {e : V → ℕ}

/-- The survivors of the rule truncation increase with `N`. -/
theorem truncationSurvivors_mono (N N' : ℕ) (hNN' : N ≤ N') (R : V) :
    G.truncationSurvivors e N R ⊆ G.truncationSurvivors e N' R :=
  fun _ hp => ⟨hp.1.trans hNN', fun S hS => (hp.2 S hS).trans hNN'⟩

/-- **The survivors of the rule truncation exhaust every rule's productions**, on every countable
skeleton: a production has finitely many references. -/
theorem exists_mem_truncationSurvivors (R : V) (p : G.Production R) :
    ∃ N, p ∈ G.truncationSurvivors e N R :=
  ⟨max (e R) ((G.mult R p).support.sup e), le_max_left _ _, fun _ hS =>
    (Finset.le_sup (Finsupp.mem_support_iff.mpr hS)).trans (le_max_right _ _)⟩

/-- A rule productive within the first `N` rules has index at most `N`. -/
theorem IsProductiveWithin.le {N : ℕ} {R : V} (h : G.IsProductiveWithin e N R) : e R ≤ N := by
  cases h with
  | step hR _ _ => exact hR

/-- **The kept productions of the rule truncation survive**: at a rule of index at most `N`, every
production all of whose references are productive within the first `N` rules is a survivor. -/
theorem truncationKept_subset_truncationSurvivors {N : ℕ} {R : V} (hR : e R ≤ N) :
    G.truncationKept e N R ⊆ G.truncationSurvivors e N R :=
  fun _ hp => ⟨hR, fun S hS => (hp S hS).le⟩

/-- **The rule truncation at the survivors' rescaled shares**: the layer operator at the shares
divided by the survivors' share scale, with the rules of index above `N` held at `⊤`, is the
charged operator at the survivors' kept shares divided by their share scale, at every vector; no
hypothesis. -/
theorem layerPhiAtShares_top_eq_chargedPhiAtShares_rescaled_truncationSurvivors
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (N : ℕ) :
    G.layerPhiAtShares γ
        (fun R p => m R p / G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R)
        {R | N < e R} (fun _ => ⊤) =
      G.chargedPhiAtShares γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
        G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) := by
  classical
  generalize hF : {R | N < e R} = F
  have hmem : ∀ S, S ∈ F ↔ N < e S := fun S => by rw [← hF]; rfl
  ext x R
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ F
  · have hR' : ¬ e R ≤ N := not_le.mpr ((hmem R).1 hR)
    rw [Set.piecewise_eq_of_mem _ _ _ hR, chargedPhiAtShares_apply]
    simp [keptShares_apply, truncationSurvivors, hR']
  · have hR' : e R ≤ N := not_lt.mp fun h => hR ((hmem R).2 h)
    rw [Set.piecewise_eq_of_notMem _ _ _ hR, chargedPhiAtShares_apply, chargedPhiAtShares_apply]
    congr 1
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ G.truncationSurvivors e N R
    · rw [keptShares_apply, Set.indicator_of_mem hp, prodCharge_eq_tsum, prodCharge_eq_tsum]
      congr 2
      refine tsum_congr fun S => ?_
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ fun h => absurd (hp.2 S hS) (not_le.mpr
          ((hmem S).1 h))]
    · rw [keptShares_apply, Set.indicator_of_notMem hp, ENNReal.zero_div]
      obtain ⟨S, hS, hSN⟩ : ∃ S, G.mult R p S ≠ 0 ∧ N < e S := by
        by_contra! h
        exact hp ⟨hR', fun S hS => h S hS⟩
      have htop : G.prodCharge γ (F.piecewise (fun _ => ⊤) x) p = ⊤ := by
        refine top_le_iff.1 (le_trans ?_ (le_add_self.trans_eq (prodCharge_eq_tsum γ _ p).symm))
        refine le_trans ?_ (ENNReal.le_tsum S)
        rw [Set.piecewise_eq_of_mem _ _ _ ((hmem S).2 hSN), ENNReal.mul_top (by exact_mod_cast hS)]
      rw [htop, ENNReal.div_top, ENNReal.zero_div]

/-- **The rescaled cut at the survivors is the rule truncation**: the least fixed point at the
survivors' kept shares divided by their share scale is the least fixed point of the layer operator
at the shares divided by the survivors' share scale with the rules of index above `N` held at `⊤`;
no hypothesis. -/
theorem chargedLfp_rescaled_truncationSurvivors_eq_lfp_layerPhiAtShares
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (N : ℕ) :
    G.chargedLfp γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
        G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) =
      OrderHom.lfp (G.layerPhiAtShares γ
        (fun R p => m R p / G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R)
        {R | N < e R} (fun _ => ⊤)) := by
  rw [layerPhiAtShares_top_eq_chargedPhiAtShares_rescaled_truncationSurvivors]
  rfl

/-- **A rule of index above `N` prices at `⊤`** in the rescaled cut at the survivors: it has no
surviving production; no hypothesis. -/
theorem chargedLfp_rescaled_truncationSurvivors_eq_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {N : ℕ} {R : V} (hR : N < e R) :
    G.chargedLfp γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
      G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) R = ⊤ := by
  classical
  rw [chargedLfp_rescaled_truncationSurvivors_eq_lfp_layerPhiAtShares]
  generalize hF : {R | N < e R} = F
  have hR' : R ∈ F := by rw [← hF]; exact hR
  rw [← OrderHom.map_lfp, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hR']

/-! ### Convergence on every countable skeleton -/

/-! ### The rows of the rescaled rule cut on every countable skeleton -/

/-- **The rescaled cut at the survivors of the rule truncation converges to the least fixed point**
at every rule, under a charge floor at shares that sum to one at every rule, zero shares allowed, on
every countable skeleton. -/
theorem tendsto_chargedLfp_rescaled_truncationSurvivors {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m) (hfl : G.HasChargeFloor γ)
    (R : V) :
    Tendsto (fun N => G.chargedLfp γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
        G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) R) atTop
      (𝓝 (G.chargedLfp γ m R)) :=
  tendsto_chargedLfp_rescaled_of_isClosedShareProfile hfl hm truncationSurvivors_mono
    exists_mem_truncationSurvivors R

/-! ### The survivors and the kept productions give different rescaled cuts -/

/-- **The rescaled cuts at the survivors and at the kept productions of the rule truncation
differ**: on the rules `R_0 → a | ⟨R_1⟩`, `R_1 → ⟨R_1⟩ | ⟨R_2⟩`, `R_2 → a | a`, indexed in this
order, at the equal shares `1/2` and the charge one, at level `N = 1` the rule `R_0` is productive
within the first `N` rules, the rescaled cut at the kept productions of the rule truncation is `1`
there and the rescaled cut at the survivors is `2`. -/
theorem exists_chargedLfp_rescaled_truncationKept_ne_truncationSurvivors :
    ∃ (G : CountableSkeleton.{0, 0} (Fin 3)) (γ : ∀ R, G.Production R → ℝ≥0)
      (m : ∀ R, G.Production R → ℝ≥0∞) (e : Fin 3 → ℕ) (N : ℕ),
      G.IsShareProfile m ∧ G.HasChargeFloor γ ∧ G.Productive ∧ G.IsProductiveWithin e N 0 ∧
      G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) 0 = 1 ∧
      G.chargedLfp γ (fun R p => G.keptShares m (G.truncationSurvivors e N) R p /
        G.shareScale (G.keptShares m (G.truncationSurvivors e N)) R) 0 = 2 := by
  let H : CountableSkeleton (Fin 3) :=
    { Production := fun _ => Bool
      countable := fun _ => inferInstance
      nonempty := fun _ => inferInstance
      mult := fun R p => if R = 2 then 0 else if p then Finsupp.single 1 1
        else if R = 0 then 0 else Finsupp.single 2 1 }
  have hpc : ∀ (x : Fin 3 → ℝ≥0∞) (R : Fin 3) (p : Bool), H.prodCharge (fun _ _ => 1) x (R := R) p =
      1 + if R = 2 then 0 else if p then x 1 else if R = 0 then 0 else x 2 := fun x R p => by
    rcases p <;> fin_cases R <;> simp [prodCharge, H]
  have hwithin : ∀ R, H.IsProductiveWithin Fin.val 1 R → R = 0 := fun R h => by
    induction h with
    | @step R hR p _ ih =>
      fin_cases R
      · rfl
      · rcases p
        · exact absurd (ih 2 (by simp [H])) (by decide)
        · exact absurd (ih 1 (by simp [H])) (by decide)
      · exact absurd hR (by decide)
  have hP2 : H.IsProductive 2 := .step (R := 2) true fun S h => by simp [H] at h
  have hdiv : (2⁻¹ : ℝ≥0∞) / 2⁻¹ = 1 := ENNReal.div_self (by simp) (by simp)
  refine ⟨H, fun _ _ => 1, fun _ _ => 2⁻¹, Fin.val, 1,
    ⟨fun _ _ => ⟨by simp, by simp⟩, fun R => ?_⟩, ⟨1, one_pos, fun _ _ => le_rfl⟩, fun R => ?_,
    .step (by decide) false fun S h => by simp [H] at h, ?_, ?_⟩
  · rw [shareScale_apply, tsum_bool, ENNReal.inv_two_add_inv_two]
  · fin_cases R
    · exact .step (R := 0) false fun S h => by simp [H] at h
    · refine .step (R := 1) false fun S h => ?_
      have hS : S = 2 := by by_contra hne; simp [H, hne] at h
      exact hS ▸ hP2
    · exact hP2
  · have hk : ∀ p, p ∈ H.truncationKept Fin.val 1 0 ↔ p = false := fun p => by
      rcases p
      · simp [truncationKept, H]
      · simp only [truncationKept, Set.mem_ofPred_eq, reduceCtorEq, iff_false, not_forall]
        exact ⟨1, by simp [H], fun h => absurd (hwithin 1 h) (by decide)⟩
    rw [← congrFun (chargedPhiAtShares_chargedLfp _ _) 0, chargedPhiAtShares_apply, tsum_bool,
      shareScale_apply, tsum_bool]
    simp [keptShares_apply, hk, hpc, hdiv]
  · set z := H.chargedLfp (fun _ _ => 1) (fun R p => H.keptShares (fun _ _ => 2⁻¹)
      (H.truncationSurvivors Fin.val 1) R p / H.shareScale (H.keptShares (fun _ _ => 2⁻¹)
        (H.truncationSurvivors Fin.val 1)) R)
    have hfix : ∀ R, z R = H.chargedPhiAtShares (fun _ _ => 1) (fun R p => H.keptShares
        (fun _ _ => 2⁻¹) (H.truncationSurvivors Fin.val 1) R p / H.shareScale (H.keptShares
          (fun _ _ => 2⁻¹) (H.truncationSurvivors Fin.val 1)) R) z R := fun R =>
      (congrFun (chargedPhiAtShares_chargedLfp _ _) R).symm
    clear_value z
    have h0 : ∀ p, p ∈ H.truncationSurvivors Fin.val 1 0 := fun p => by
      rcases p <;> simp [truncationSurvivors, H, Finsupp.single_apply_ne_zero]
    have h1 : ∀ p, p ∈ H.truncationSurvivors Fin.val 1 1 ↔ p = true := fun p => by
      rcases p <;> simp [truncationSurvivors, H, Finsupp.single_apply_ne_zero]
    have hz1 : z 1 = 1 + z 1 := by
      conv_lhs => rw [hfix 1, chargedPhiAtShares_apply, tsum_bool, shareScale_apply, tsum_bool]
      simp [keptShares_apply, h1, hpc, hdiv]
    have hz1top : z 1 = ⊤ := by
      by_contra hne
      lift z 1 to ℝ≥0 using hne with t
      have : (t : ℝ≥0∞) = ((1 + t : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_one]; exact hz1
      exact (lt_add_of_pos_left t one_pos).ne (ENNReal.coe_injective this)
    rw [hfix 0, chargedPhiAtShares_apply, tsum_bool, shareScale_apply, tsum_bool]
    simp [keptShares_apply, h0, hpc, hz1top, ENNReal.inv_two_add_inv_two]

end CountableSkeleton

end PricedGrammars
