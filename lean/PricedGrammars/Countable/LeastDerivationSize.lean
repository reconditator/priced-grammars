/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Real.ENatENNReal
public import PricedGrammars.Countable.Derivations
public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.BoundedChargeProfiles

/-!
# The least derivation size and the existence of bounded-charge profiles

The least derivation size `|R|_min` of a rule is the least number of nodes of a finite derivation
from it (`⊤` where there is none). Every supersolution of the charged operator at shares of share
scale at most one lies above `γ_min·|R|_min`, the least fixed point among them. With charges in
`[γ_min, γ_max]` this decides when bounded-charge profiles exist: some share profile has
`sup_R Γ̄_sp(R) < ∞` exactly when `|R|_min` is bounded over the rules. For "if", the root
productions of least derivations are witness productions of bounded size and height, and a share
profile giving each of them share at least `1/2` is of bounded charge; for "only if", the lower
bound gives `|R|_min ≤ sup Γ̄_sp/γ_min`.

## Main definitions

* `CountableSkeleton.leastDerivationSize` — `|R|_min = ⨅ D, D.nodeCount ∈ ℕ∞`.

## Main results

* `CountableSkeleton.exists_nodeCount_eq_leastDerivationSize` — where finite, `|R|_min` is the
  size of some derivation.
* `CountableSkeleton.leastDerivationSize_le_one_add_sum` — `|R|_min ≤ 1 + Σ_S c_p(S)·|S|_min` for
  every production `p` of `R` whose referenced rules have derivations.
* `CountableSkeleton.exists_production_of_leastDerivationSize_ne_top` — where finite, some
  production of `R` has `|p| < |R|_min` and references only rules of smaller least size.
* `CountableSkeleton.leastCharge_mul_leastDerivationSize_le` — at shares of share scale at most
  one at every rule, every supersolution `z` has `γ_min·|R|_min ≤ z(R)`; no other hypothesis.
* `CountableSkeleton.exists_isShareProfile_inv_two_le` — for any choice of one production per
  rule, some share profile gives each chosen production share at least `1/2`.
* `CountableSkeleton.boundedChargeProfiles_nonempty_of_leastDerivationSize_le` — at a bounded
  charge, `|R|_min ≤ L` at every rule gives a bounded-charge profile.
* `CountableSkeleton.exists_leastDerivationSize_le_of_mem_boundedChargeProfiles` — under a charge
  floor, a bounded-charge profile bounds `|R|_min` over the rules.
* `CountableSkeleton.boundedChargeProfiles_nonempty_iff` — under a charge floor and a bounded
  charge, bounded-charge profiles exist iff `|R|_min` is bounded over the rules.

## Modeling decisions

* **Size in `ℕ∞`.** `|R|_min` is an infimum in `ℕ∞`, attained where finite (`ℕ∞` is well
  ordered); it is read in `[0, ∞]` through `ENat.toENNReal` where it meets charges. "Bounded over
  the rules" is one natural number `L` above `|R|_min` at every rule.
* **The bound holds for every supersolution**, not only the least fixed point; at a rule with no
  derivation it says `z(R) = ∞` under a charge floor.
* **The constructed profile** gives the root production of a least derivation of every rule share
  `(a_p + 1)/(Σ_q a_q + 1)` and every other production `a_p/(Σ_q a_q + 1)`, with
  `a_p = 2^{−(e(p)+1)}` for an injection `e` of the rule's countably many productions into `ℕ`.

## Scope

* The "if" direction uses only the upper charge bound and the "only if" direction only the
  charge floor; neither is claimed without its hypothesis.
* No explicit bound on `sup Γ̄_sp` in terms of `L` is stated (the construction gives one through
  `CountableSkeleton.mem_boundedChargeProfiles_of_witness`).
* A skeleton whose least derivation sizes are unbounded, with no bounded-charge profile at a charge
  floor, is in `CountableSkeleton.BoundaryWalkWitness.not_exists_witnessBase`.

## Tags

countable skeleton, least derivation size, bounded-charge profile, supersolution, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The least derivation size** of a rule: the least number of nodes of a finite derivation
from it, in `ℕ∞`; it is `⊤` at a rule with no derivation. -/
def leastDerivationSize (R : V) : ℕ∞ := ⨅ D : G.Derivation R, (D.nodeCount : ℕ∞)

variable {G}

/-- The least derivation size is at most the size of every derivation. -/
theorem leastDerivationSize_le {R : V} (D : G.Derivation R) :
    G.leastDerivationSize R ≤ D.nodeCount :=
  iInf_le (fun D : G.Derivation R => (D.nodeCount : ℕ∞)) D

/-- **The least derivation size is attained** where it is finite. -/
theorem exists_nodeCount_eq_leastDerivationSize {R : V} (h : G.leastDerivationSize R ≠ ⊤) :
    ∃ D : G.Derivation R, (D.nodeCount : ℕ∞) = G.leastDerivationSize R := by
  have : Nonempty (G.Derivation R) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by rw [leastDerivationSize, iInf_of_empty])
  obtain ⟨D, hD⟩ := ciInf_mem (fun D : G.Derivation R => (D.nodeCount : ℕ∞))
  exact ⟨D, hD⟩

/-- **The least derivation size through a production**: for a production `p` of `R` whose
referenced rules all have a derivation, `|R|_min ≤ 1 + Σ_S c_p(S)·|S|_min`. -/
theorem leastDerivationSize_le_one_add_sum {R : V} (p : G.Production R)
    (hfin : ∀ S, G.mult R p S ≠ 0 → G.leastDerivationSize S ≠ ⊤) :
    (G.leastDerivationSize R : ℝ≥0∞) ≤
      1 + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.leastDerivationSize S := by
  have hex : ∀ S, G.mult R p S ≠ 0 →
      ∃ D : G.Derivation S, (D.nodeCount : ℕ∞) = G.leastDerivationSize S :=
    fun S hS => exists_nodeCount_eq_leastDerivationSize (hfin S hS)
  choose D hD using hex
  let ch : ∀ S, Fin (G.mult R p S) → G.Derivation S := fun S i => D S (Nat.pos_of_ne_zero
    (fun h => (Fin.elim0 (h ▸ i))) |>.ne')
  calc (G.leastDerivationSize R : ℝ≥0∞)
        ≤ (((Derivation.node p ch).nodeCount : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.mpr (leastDerivationSize_le _)
    _ = ((Derivation.node p ch).nodeCount : ℝ≥0∞) := ENat.toENNReal_coe _
    _ = 1 + ∑ S ∈ (G.mult R p).support, ∑ i, ((ch S i).nodeCount : ℝ≥0∞) := by
        rw [Derivation.nodeCount_node]
        push_cast
        rfl
    _ = 1 + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.leastDerivationSize S := by
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS' : G.mult R p S ≠ 0 := Finsupp.mem_support_iff.mp hS
        have hval : ∀ i, ((ch S i).nodeCount : ℝ≥0∞) = G.leastDerivationSize S := fun i => by
          rw [← hD S hS', ENat.toENNReal_coe]
        simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Every supersolution lies above `γ_min` times the least derivation size**: at shares of
share scale at most one at every rule, a vector `z` with `Φ_m(z) ≤ z` has
`γ_min·|R|_min ≤ z(R)` at every rule; in particular the least fixed point does. -/
theorem leastCharge_mul_leastDerivationSize_le {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R, G.shareScale m R ≤ 1) {z : V → ℝ≥0∞}
    (hz : G.IsSupersolution γ m z) (R : V) :
    G.leastCharge γ * G.leastDerivationSize R ≤ z R := by
  set g := G.leastCharge γ with hg
  have hgt : g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ R (G.nonempty R).some)
  rcases eq_or_ne g 0 with hg0 | hg0
  · rw [hg0, zero_mul]
    exact zero_le
  have key : ∀ k : ℕ, ∀ R, z R < g * k → g * G.leastDerivationSize R ≤ z R := by
    intro k
    induction k with
    | zero =>
      intro R hR
      rw [Nat.cast_zero, mul_zero] at hR
      exact absurd hR (not_lt.mpr zero_le)
    | succ k ih =>
      intro R hR
      have hzt : z R ≠ ⊤ := hR.ne_top
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      set δ := min (ε : ℝ≥0∞) (g * ((k + 1 : ℕ) : ℝ≥0∞) - z R) with hδ
      have hδ0 : 0 < δ := lt_min (ENNReal.coe_pos.mpr hε) (tsub_pos_of_lt hR)
      obtain ⟨p, hp⟩ : ∃ p : G.Production R, G.prodCharge γ z p < z R + δ := by
        by_contra hne
        push Not at hne
        exact absurd ((le_chargedPhiAtShares_of_forall_le γ (hm R) hne).trans (hz R))
          (not_le.mpr (ENNReal.lt_add_right hzt hδ0.ne'))
      have hzδ : z R + δ ≤ g * ((k + 1 : ℕ) : ℝ≥0∞) :=
        (add_le_add le_rfl (min_le_right _ _)).trans (by rw [add_tsub_cancel_of_le hR.le])
      have hS : ∀ S, G.mult R p S ≠ 0 → z S < g * k := fun S hS => by
        have h2 : z S + g < g * k + g :=
          calc z S + g = g + z S := add_comm _ _
            _ ≤ γ R p + z S := add_le_add (leastCharge_le γ R p) le_rfl
            _ ≤ G.prodCharge γ z p := add_le_prodCharge γ z hS
            _ < z R + δ := hp
            _ ≤ g * ((k + 1 : ℕ) : ℝ≥0∞) := hzδ
            _ = g * k + g := by rw [Nat.cast_succ, mul_add, mul_one]
        exact (ENNReal.add_lt_add_iff_right hgt).mp h2
      have hIH : ∀ S, G.mult R p S ≠ 0 → g * G.leastDerivationSize S ≤ z S :=
        fun S hS' => ih S (hS S hS')
      have hfin : ∀ S, G.mult R p S ≠ 0 → G.leastDerivationSize S ≠ ⊤ := fun S hS' h => by
        have h1 := hIH S hS'
        rw [h, ENat.toENNReal_top, ENNReal.mul_top hg0] at h1
        exact (hS S hS').ne_top (top_le_iff.mp h1)
      calc g * G.leastDerivationSize R
          ≤ g * (1 + ∑ S ∈ (G.mult R p).support,
              (G.mult R p S : ℝ≥0∞) * G.leastDerivationSize S) := by
            gcongr
            exact leastDerivationSize_le_one_add_sum p hfin
        _ = g + ∑ S ∈ (G.mult R p).support,
              (G.mult R p S : ℝ≥0∞) * (g * G.leastDerivationSize S) := by
            rw [mul_add, mul_one, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun S _ => by ring
        _ ≤ γ R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * z S := by
            gcongr with S hS
            · exact leastCharge_le γ R p
            · exact hIH S (Finsupp.mem_support_iff.mp hS)
        _ = G.prodCharge γ z p := rfl
        _ ≤ z R + δ := hp.le
        _ ≤ z R + ε := add_le_add le_rfl (min_le_left _ _)
  rcases eq_or_ne (z R) ⊤ with hzt | hzt
  · rw [hzt]
    exact le_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hg0 hzt
  exact key n R (by rwa [mul_comm])

/-- **The root production of a least derivation**: at a rule with a derivation, some production
`p` has every referenced rule of smaller least derivation size and `|p| < |R|_min`. -/
theorem exists_production_of_leastDerivationSize_ne_top {R : V}
    (h : G.leastDerivationSize R ≠ ⊤) :
    ∃ p : G.Production R, (∀ S, G.mult R p S ≠ 0 →
      G.leastDerivationSize S < G.leastDerivationSize R) ∧
        (G.refCount p : ℕ∞) < G.leastDerivationSize R := by
  obtain ⟨D, hD⟩ := exists_nodeCount_eq_leastDerivationSize h
  rw [← hD]
  cases D with
  | node p ch =>
    refine ⟨p, fun S hS => ?_, ?_⟩
    · have hmem : S ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hS
      have i0 : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
      refine (leastDerivationSize_le (ch S i0)).trans_lt (Nat.cast_lt.mpr ?_)
      rw [Derivation.nodeCount_node]
      have h1 : (ch S i0).nodeCount ≤ ∑ i, (ch S i).nodeCount :=
        Finset.single_le_sum (f := fun i => (ch S i).nodeCount) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ i0)
      have h2 : ∑ i, (ch S i).nodeCount ≤
          ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeCount :=
        Finset.single_le_sum (f := fun S => ∑ i, (ch S i).nodeCount)
          (fun _ _ => Nat.zero_le _) hmem
      omega
    · refine Nat.cast_lt.mpr ?_
      rw [Derivation.nodeCount_node, refCount, Finsupp.degree_apply]
      have h1 : ∑ S ∈ (G.mult R p).support, G.mult R p S ≤
          ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeCount :=
        Finset.sum_le_sum fun S _ => by
          calc G.mult R p S = ∑ _i : Fin (G.mult R p S), 1 := by simp
            _ ≤ ∑ i, (ch S i).nodeCount :=
              Finset.sum_le_sum fun i _ => Derivation.one_le_nodeCount _
      omega

/-- **A share profile with a share floor on chosen productions**: for any choice of one
production `w R` at every rule, some share profile gives `w R` share at least `1/2`. -/
theorem exists_isShareProfile_inv_two_le (w : ∀ R, G.Production R) :
    ∃ m, G.IsShareProfile m ∧ ∀ R, 2⁻¹ ≤ m R (w R) := by
  classical
  have he : ∀ R, ∃ e : G.Production R → ℕ, Function.Injective e := fun R => by
    have := G.countable R
    exact Countable.exists_injective_nat _
  choose e he using he
  set a : ∀ R, G.Production R → ℝ≥0∞ := fun R p => 2⁻¹ ^ (e R p + 1) with ha
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hA : ∀ R, ∑' p, a R p ≤ 1 := fun R =>
    hgeom ▸ ENNReal.tsum_comp_le_tsum_of_injective (he R) (fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1))
  have hAt : ∀ R, ∑' p, a R p + 1 ≠ ⊤ := fun R =>
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (hA R), ENNReal.one_ne_top⟩
  have hA0 : ∀ R, ∑' p, a R p + 1 ≠ 0 := fun R => by simp
  refine ⟨fun R p => (a R p + if p = w R then 1 else 0) / (∑' q, a R q + 1),
    ⟨fun R p => ⟨?_, ?_⟩, fun R => ?_⟩, fun R => ?_⟩
  · refine ENNReal.div_pos_iff.mpr ⟨?_, hAt R⟩
    exact (ENNReal.pow_pos (by norm_num) _ |>.trans_le le_self_add).ne'
  · refine ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩) (hA0 R)
    · exact ENNReal.pow_ne_top (by norm_num)
    · split_ifs <;> simp
  · simp only [shareScale_apply, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, tsum_ite_eq]
    exact ENNReal.mul_inv_cancel (hA0 R) (hAt R)
  · calc (2⁻¹ : ℝ≥0∞) ≤ (∑' q, a R q + 1)⁻¹ := by
          refine ENNReal.inv_le_inv.mpr ?_
          calc ∑' q, a R q + 1 ≤ 1 + 1 := add_le_add (hA R) le_rfl
            _ = 2 := one_add_one_eq_two
      _ = 1 / (∑' q, a R q + 1) := (one_div _).symm
      _ ≤ (a R (w R) + 1) / (∑' q, a R q + 1) := by gcongr; exact le_add_self
      _ = _ := by simp only [if_true]

/-! ### Bounded-charge profiles exist iff the least derivation size is bounded -/

/-- **Bounded least derivation size gives a bounded-charge profile** at a bounded charge: if
`|R|_min ≤ L` at every rule and every charge is at most some constant, some share profile has
`sup_R Γ̄_sp(R) < ∞`. -/
theorem boundedChargeProfiles_nonempty_of_leastDerivationSize_le {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsBoundedCharge γ) {L : ℕ} (hL : ∀ R, G.leastDerivationSize R ≤ L) :
    (G.boundedChargeProfiles γ).Nonempty := by
  have hfin : ∀ R, G.leastDerivationSize R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top L) (hL R)
  choose w hw using fun R => exists_production_of_leastDerivationSize_ne_top (hfin R)
  obtain ⟨C, hC⟩ := hγ
  obtain ⟨m, hm, hm2⟩ := exists_isShareProfile_inv_two_le w
  have hcoe : ∀ R, ((G.leastDerivationSize R).toNat : ℕ∞) = G.leastDerivationSize R :=
    fun R => ENat.natCast_toNat (hfin R)
  refine ⟨m, mem_boundedChargeProfiles_of_witness hm w
    (ht := fun R => (G.leastDerivationSize R).toNat) (nw := L + 1) (bd := L) (γmax := C)
    (fun R => ?_) (fun R S hS => ?_) (fun R => ?_) (fun R => hC R (w R)) (by norm_num) hm2⟩
  · have h := hL R
    rw [← hcoe R, Nat.cast_le] at h
    omega
  · have h := (hw R).1 S hS
    rwa [← hcoe R, ← hcoe S, Nat.cast_lt] at h
  · have h := (hw R).2.trans_le (hL R)
    exact (Nat.cast_lt.mp h).le

/-- **A bounded-charge profile bounds the least derivation size** under a charge floor: if some
share profile has `sup_R Γ̄_sp(R) < ∞`, then `|R|_min` is bounded over the rules (by
`sup Γ̄_sp/γ_min`). -/
theorem exists_leastDerivationSize_le_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) :
    ∃ L : ℕ, ∀ R, G.leastDerivationSize R ≤ L := by
  set B := ⨆ R, G.chargedLfp γ m R with hB
  have hg0 : G.leastCharge γ ≠ 0 := ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  have hBg : B / G.leastCharge γ ≠ ⊤ := ENNReal.div_ne_top hm.2.ne hg0
  refine ⟨⌈(B / G.leastCharge γ).toNNReal⌉₊, fun R => ?_⟩
  have hgt : G.leastCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ R (G.nonempty R).some)
  have h1 : G.leastCharge γ * G.leastDerivationSize R ≤ B :=
    (leastCharge_mul_leastDerivationSize_le (fun R => (hm.1.2 R).le)
      (chargedPhiAtShares_chargedLfp γ m).le R).trans (le_iSup _ R)
  have h2 : (G.leastDerivationSize R : ℝ≥0∞) ≤ B / G.leastCharge γ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl hgt), mul_comm]
    exact h1
  have h3 : B / G.leastCharge γ ≤ ((⌈(B / G.leastCharge γ).toNNReal⌉₊ : ℕ∞) : ℝ≥0∞) := by
    rw [ENat.toENNReal_coe, ← ENNReal.coe_toNNReal hBg, ← ENNReal.coe_natCast,
      ENNReal.coe_le_coe]
    exact Nat.le_ceil _
  exact ENat.toENNReal_le.mp (h2.trans h3)

/-- **The bounded-charge profiles are nonempty iff the least derivation size is bounded over the
rules**, with charges in `[γ_min, γ_max]`: a charge floor and a bounded charge. -/
theorem boundedChargeProfiles_nonempty_iff {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hγ : G.IsBoundedCharge γ) :
    (G.boundedChargeProfiles γ).Nonempty ↔ ∃ L : ℕ, ∀ R, G.leastDerivationSize R ≤ L :=
  ⟨fun ⟨_, hm⟩ => exists_leastDerivationSize_le_of_mem_boundedChargeProfiles hfl hm,
    fun ⟨_, hL⟩ => boundedChargeProfiles_nonempty_of_leastDerivationSize_le hγ hL⟩

end CountableSkeleton

end PricedGrammars

end
