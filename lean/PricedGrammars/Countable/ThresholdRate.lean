/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import PricedGrammars.Classical.Analysis.ENNRealTsumAverage
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing

/-!
# The threshold rate: a supremum of lower brackets and a lower bound for the path-divergent class

For a law `Q` with mean matrix `M_Q` and charge per node `d^γ_Q`, and a vector `y` finite and
positive at every rule, the family of `Q` at `y` (`CountableSkeleton.lawFamily`) has the share scale
`ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`, and its *lower bracket* is
`inf_R (ms_R(sp^y) − d^γ_Q(R)/y(R)) = inf_R (M_Q y)(R)/y(R)`. The threshold rate is the bounded
Collatz–Wielandt number `ρ_1c` (`CountableSkeleton.boundedCollatzWielandt`). This module shows:
* every lower bracket of a bounded `y`, at every charge, is at most `ρ_1c` at every rule;
* with finitely many productions at every rule and an irreducible mean matrix, `ρ_1c` is the
  supremum of the lower brackets over the bounded `y` at every charge: their least upper bound,
  which a bracket may attain at a finite rate; with finitely many productions at every rule each
  lower bracket is finite, so an infinite `ρ_1c` is never attained by one;
* with at most `bd` references per production, `ρ_1c` is at most the least share scale of the
  path-divergent class: below `ρ_1c` a dial vector of a path-divergent charge would give a
  production path of finite charge, chosen step by step along the vector `u` of `ρ_1c`;
* at a positive charge every share scale of a solved pair over `Q` is a function of `(M_Q, d^γ_Q)`,
  so two laws with one mean matrix and one charge per node have, at every `y`, the same share
  scales.

## Main results

* `CountableSkeleton.iInf_shareScale_lawFamily_sub_le_boundedCollatzWielandt` — any law, any
  charge, `y` positive and bounded: the lower bracket is at most `ρ_1c(R)` at every rule.
* `CountableSkeleton.iSup_iInf_shareScale_lawFamily_sub_eq_boundedCollatzWielandt` — finitely many
  productions at every rule, irreducible `M_Q`, any charge: the supremum of the lower brackets over
  the bounded `y` positive at every rule is `ρ_1c(R)`, at every rule `R`.
* `CountableSkeleton.isLUB_iInf_shareScale_lawFamily_sub_boundedCollatzWielandt` — the same as a
  least upper bound; `CountableSkeleton.iInf_shareScale_lawFamily_sub_ne_top` — where every rule has
  finitely many productions each lower bracket is finite.
* `CountableSkeleton.boundedCollatzWielandt_le_of_isDialVector`,
  `CountableSkeleton.boundedCollatzWielandt_le_leastShareScale_pathDivergentChargeClass` — at most
  `bd` references per production, a law: `ρ_1c(R) ≤ 𝔰` for every dial vector at share scale `𝔰` of a
  charge whose sum along every infinite production path is infinite, so `ρ_1c(R) ≤ 𝔰*_{PD}`.
* `CountableSkeleton.IsSolvedPair.shareScale_eq_of_pricingOutput_eq` — positive charge: the share
  scale of a solved pair `(m, y)` over `Q` is `(d^γ_Q + M_Q y)/y`.
* `CountableSkeleton.shareScale_lawFamily_eq_of_meanMatrix_eq_of_chargePerNode_eq`,
  `CountableSkeleton.exists_isSolvedPair_shareScale_eq_of_meanMatrix_eq_of_chargePerNode_eq` — two
  laws with one mean matrix and one charge per node have the same share scales along their families,
  and at a positive charge every solved pair over the first has a solved pair over the second
  (strictly positive) at the same `y` with the same share scales.

## Modeling decisions

* **Bounded solved charges.** The lower bracket is taken over the family of `Q` at the vectors `y`
  positive at every rule with `⨆ R, y R ≠ ∞`; at a positive charge and a strictly positive law each
  such `y` is the solved charge of the solved pair `(sp^y, y)` with output `Q`
  (`CountableSkeleton.lawFamily_prices`), and every solved pair with output `Q` is of this form
  (`CountableSkeleton.IsSolvedCharge.lawFamily_pricedLaw`). The statements on the family hold at any
  nonnegative function `γ` in place of the charge and need no positivity of the law.
* **The lower bracket in `[0, ∞]`** is written with truncated subtraction,
  `ms_R(sp^y) − d^γ_Q(R)/y(R)`; it equals `(M_Q y)(R)/y(R)` where the charge per node is finite
  (where every rule has finitely many productions), and is at most it always.
* **The path-divergent class** is `CountableSkeleton.pathDivergentChargeClass`, the charge half of
  (PD); only the divergence along infinite production paths is used.
* **Values at every rate.** `ρ_1c ∈ [0, ∞]`; the supremum statement holds at `ρ_1c = ∞` as well.

## Scope

* Whether the supremum of the lower brackets is attained at a finite `ρ_1c` is not treated. The
  lower bound `ρ_1c ≤ 𝔰*_{PD}` is proved under boundedly many references per production only. The
  threshold rate can lie strictly below the least share scale of the path-divergent charges
  (`CountableSkeleton.ExitClimbWitness.boundedCollatzWielandt_lt_leastShareScale_eq_globalRate`),
  and that strictly below the global rate
  (`CountableSkeleton.BlockClimbWitness.boundedCollatzWielandt_eq_leastShareScale_lt`).
* The share scales are compared at one charge; nothing is claimed for laws whose charges per node
  agree at one charge only, beyond that charge.

## References

P. Maillard, O. Tough (generalised principal eigenvalues of nonnegative kernels).

## Tags

countable skeleton, threshold rate, Collatz–Wielandt, lower bracket, share scale, path divergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The lower bracket -/

/-- The lower bracket at a rule is at most `(M_Q y)(R)/y(R)`, with no hypothesis. -/
theorem shareScale_lawFamily_sub_le (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (y : V → ℝ≥0∞) (R : V) :
    G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R ≤
      (G.meanMatrix Q.rows • y) R / y R := by
  rw [shareScale_lawFamily, Pi.add_apply, ENNReal.add_div]
  exact tsub_le_iff_left.mpr le_rfl

/-- Where `y(R) ≠ 0` and the charge per node is finite, the lower bracket at a rule is
`(M_Q y)(R)/y(R)`. -/
theorem shareScale_lawFamily_sub_eq (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (y : V → ℝ≥0∞) {R : V} (hy : y R ≠ 0) (hd : G.chargePerNode γ Q.rows R ≠ ⊤) :
    G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R =
      (G.meanMatrix Q.rows • y) R / y R := by
  rw [shareScale_lawFamily, Pi.add_apply, ENNReal.add_div]
  exact ENNReal.add_sub_cancel_left (ENNReal.div_ne_top hd hy)

/-- On a skeleton with finitely many productions at every rule the charge per node of a law is
finite. -/
theorem chargePerNode_ne_top_of_hasFiniteProductions (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V) :
    G.chargePerNode γ Q.rows R ≠ ⊤ := by
  have := hrow R
  have : Fintype (G.Production R) := Fintype.ofFinite _
  rw [chargePerNode_apply, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top

/-- **Every lower bracket is at most the threshold rate**: for any law, any charge and a bounded `y`
positive at every rule, `inf_R (ms_R(sp^y) − d^γ_Q(R)/y(R)) ≤ ρ_1c(R₀)` at every rule `R₀`. -/
theorem iInf_shareScale_lawFamily_sub_le_boundedCollatzWielandt (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R) (hb : (⨆ R, y R) ≠ ⊤) (R₀ : V) :
    ⨅ R, (G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R) ≤
      G.boundedCollatzWielandt Q.rows R₀ :=
  (iInf_mono fun R => shareScale_lawFamily_sub_le γ Q y R).trans
    (iInf_smul_div_le_boundedCollatzWielandt _ hpos hb R₀)

/-- **The threshold rate is the supremum of the lower brackets over bounded solved charges**: on
a skeleton with finitely many productions at every rule, for a law with an irreducible mean matrix
and at every charge, the supremum over the bounded `y` positive at every rule of `inf_R (ms_R(sp^y)
− d^γ_Q(R)/y(R))` is `ρ_1c(R₀)`, at every rule `R₀`. -/
theorem iSup_iInf_shareScale_lawFamily_sub_eq_boundedCollatzWielandt (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (R₀ : V) :
    ⨆ (y : V → ℝ≥0∞) (_ : ∀ R, 0 < y R) (_ : (⨆ R, y R) ≠ ⊤),
        ⨅ R, (G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R) =
      G.boundedCollatzWielandt Q.rows R₀ := by
  rw [boundedCollatzWielandt_eq, ← hK.iSup_iInf_smul_div_eq_boundedCollatzWielandt R₀]
  refine iSup_congr fun y => iSup_congr fun hpos => iSup_congr fun _ => iInf_congr fun R => ?_
  exact shareScale_lawFamily_sub_eq γ Q y (hpos R).ne'
    (chargePerNode_ne_top_of_hasFiniteProductions hrow γ Q R)

/-- **The threshold rate is a supremum of lower brackets**: on a skeleton with finitely many
productions at every rule, for a law with an irreducible mean matrix and at every charge, `ρ_1c(R₀)`
is the least upper bound of the lower brackets of the bounded `y` positive at every rule. -/
theorem isLUB_iInf_shareScale_lawFamily_sub_boundedCollatzWielandt (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (R₀ : V) :
    IsLUB {b | ∃ y : V → ℝ≥0∞, (∀ R, 0 < y R) ∧ (⨆ R, y R) ≠ ⊤ ∧
        b = ⨅ R, (G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R)}
      (G.boundedCollatzWielandt Q.rows R₀) := by
  rw [← iSup_iInf_shareScale_lawFamily_sub_eq_boundedCollatzWielandt hrow γ Q hK R₀]
  constructor
  · rintro b ⟨y, hpos, hb, rfl⟩
    exact le_iSup_of_le y (le_iSup_of_le hpos (le_iSup_of_le hb le_rfl))
  · intro c hc
    exact iSup_le fun y => iSup_le fun hpos => iSup_le fun hb => hc ⟨y, hpos, hb, rfl⟩

/-- **With finitely many productions at every rule every lower bracket is finite**: for a law, any
charge and `y` finite and positive at every rule, `inf_R (ms_R(sp^y) − d^γ_Q(R)/y(R)) < ∞` (a rule
is given). So an infinite threshold rate is reached by no single lower bracket. -/
theorem iInf_shareScale_lawFamily_sub_ne_top (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R)
    (hfin : ∀ R, y R ≠ ⊤) (R₀ : V) :
    ⨅ R, (G.shareScale (G.lawFamily γ Q y) R - G.chargePerNode γ Q.rows R / y R) ≠ ⊤ := by
  have := hrow R₀
  refine ne_top_of_le_ne_top ?_ ((iInf_le _ R₀).trans tsub_le_self)
  exact shareScale_lawFamily_ne_top Q (hpos R₀) hfin

/-! ### The lower bound for the path-divergent class -/

/-- The total multiplicity of the references of a production is their number. -/
theorem tsum_mult_eq_refCount {R : V} (p : G.Production R) :
    ∑' S, (G.mult R p S : ℝ≥0∞) = G.refCount p := by
  rw [tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero]]
  rw [refCount, Finsupp.degree_apply, Nat.cast_sum]

/-- The mean matrix applied to `u`, as a double series over productions and rules. -/
theorem meanMatrix_smul_apply_eq_tsum_tsum (Q : ∀ R, G.Production R → ℝ≥0∞) (u : V → ℝ≥0∞)
    (R : V) :
    (G.meanMatrix Q • u) R = ∑' p, ∑' S, Q R p * G.mult R p S * u S := by
  rw [NonnegKernel.smul_apply]
  simp_rw [meanMatrix_apply, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

/-- **One step of the spine below the threshold rate**: with at most `bd` references per production,
for a dial vector `y` at share scale `𝔰 ≠ ∞` of a law and a bounded `u ≥ 0` with `ρ u ≤ M_Q u`,
`ρ ∈ (0, ∞)`, at a rule `T` with `u(T) ≠ 0` some production `p` of `T` references a rule `S` with
`u(S) ≠ 0` and `y(S)/u(S) + γ(p)/C ≤ (𝔰/ρ)(y(T)/u(T))`, where `C = bd ⨆ u + 1`. -/
theorem exists_spine_step {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} {s : ℝ≥0∞} (hs : s ≠ ⊤) {y : V → ℝ≥0∞}
    (hy : G.IsDialVector γ Q.rows s y) {ρ : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρ : ρ ≠ ⊤)
    {u : V → ℝ≥0∞} (hu : (⨆ R, u R) ≠ ⊤) (h : ρ • u ≤ G.meanMatrix Q.rows • u) {T : V}
    (hT : u T ≠ 0) :
    ∃ (p : G.Production T) (S : V), G.mult T p S ≠ 0 ∧ u S ≠ 0 ∧
      y S / u S + γ T p / ((bd : ℝ≥0∞) * (⨆ R, u R) + 1) ≤ s / ρ * (y T / u T) := by
  set U := ⨆ R, u R
  set C : ℝ≥0∞ := (bd : ℝ≥0∞) * U + 1 with hCdef
  have hC0 : C ≠ 0 := by simp [hCdef]
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hu,
    ENNReal.one_ne_top⟩
  have huT : u T ≠ ⊤ := ne_top_of_le_ne_top hu (le_iSup u T)
  have hyT : y T ≠ ⊤ := hy.2.1 T
  have hbody : ∀ p : G.Production T, ∑' S, (G.mult T p S : ℝ≥0∞) * u S ≤ C := fun p =>
    calc ∑' S, (G.mult T p S : ℝ≥0∞) * u S ≤ ∑' S, (G.mult T p S : ℝ≥0∞) * U :=
          ENNReal.tsum_le_tsum fun S => by gcongr; exact le_iSup u S
      _ = G.refCount p * U := by rw [ENNReal.tsum_mul_right, tsum_mult_eq_refCount]
      _ ≤ (bd : ℝ≥0∞) * U := by gcongr; exact_mod_cast hbd T p
      _ ≤ C := le_self_add
  let w : G.Production T × V → ℝ≥0∞ := fun x => Q.rows T x.1 * G.mult T x.1 x.2 * u x.2
  let f : G.Production T × V → ℝ≥0∞ := fun x => y x.2 / u x.2 + γ T x.1 / C
  have hW : ∑' x, w x = (G.meanMatrix Q.rows • u) T := by
    rw [meanMatrix_smul_apply_eq_tsum_tsum]
    exact ENNReal.tsum_prod (f := fun p S => w (p, S))
  have hWle : (G.meanMatrix Q.rows • u) T ≤ C := by
    rw [meanMatrix_smul_apply_eq_tsum_tsum]
    calc ∑' p, ∑' S, Q.rows T p * G.mult T p S * u S
        = ∑' p, Q.rows T p * ∑' S, (G.mult T p S : ℝ≥0∞) * u S := by
          simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      _ ≤ ∑' p, Q.rows T p * C := ENNReal.tsum_le_tsum fun p => by gcongr; exact hbody p
      _ = C := by rw [ENNReal.tsum_mul_right, ProperLaw.tsum_rows, one_mul]
  have hWge : ρ * u T ≤ (G.meanMatrix Q.rows • u) T := by
    have := h T
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hW0 : ∑' x, w x ≠ 0 := by
    rw [hW]
    exact ne_of_gt ((ENNReal.mul_pos hρ0 hT).trans_le hWge)
  have hWt : ∑' x, w x ≠ ⊤ := by
    rw [hW]
    exact ne_top_of_le_ne_top hCt hWle
  have hsum : ∑' x, w x * f x ≤ s * y T := by
    have hterm : ∀ p S, Q.rows T p * G.mult T p S * u S * (y S / u S + γ T p / C) ≤
        Q.rows T p * ((G.mult T p S : ℝ≥0∞) * y S) +
          Q.rows T p * (γ T p / C) * ((G.mult T p S : ℝ≥0∞) * u S) := fun p S => by
      rw [mul_add]
      gcongr ?_ + ?_
      · calc Q.rows T p * G.mult T p S * u S * (y S / u S)
            = Q.rows T p * G.mult T p S * (u S * (y S / u S)) := by ring
          _ ≤ Q.rows T p * G.mult T p S * y S := by gcongr; exact ENNReal.mul_div_le
          _ = _ := by ring
      · exact le_of_eq (by ring)
    calc ∑' x, w x * f x = ∑' p, ∑' S, Q.rows T p * G.mult T p S * u S *
          (y S / u S + γ T p / C) := ENNReal.tsum_prod (f := fun p S => w (p, S) * f (p, S))
      _ ≤ ∑' p, ∑' S, (Q.rows T p * ((G.mult T p S : ℝ≥0∞) * y S) +
          Q.rows T p * (γ T p / C) * ((G.mult T p S : ℝ≥0∞) * u S)) :=
          ENNReal.tsum_le_tsum fun p => ENNReal.tsum_le_tsum fun S => hterm p S
      _ = ∑' p, (Q.rows T p * ∑' S, (G.mult T p S : ℝ≥0∞) * y S +
          Q.rows T p * (γ T p / C) * ∑' S, (G.mult T p S : ℝ≥0∞) * u S) := by
          refine tsum_congr fun p => ?_
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ∑' p, (Q.rows T p * ∑' S, (G.mult T p S : ℝ≥0∞) * y S + Q.rows T p * γ T p) :=
          ENNReal.tsum_le_tsum fun p => by
            refine add_le_add_right ?_ (Q.rows T p * ∑' S, (G.mult T p S : ℝ≥0∞) * y S)
            calc Q.rows T p * (γ T p / C) * ∑' S, (G.mult T p S : ℝ≥0∞) * u S
                ≤ Q.rows T p * (γ T p / C) * C := by gcongr; exact hbody p
              _ = Q.rows T p * γ T p := by
                rw [mul_assoc, ENNReal.div_mul_cancel hC0 hCt]
      _ = (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) T := by
          rw [chargePerNode_add_meanMatrix_smul_apply]
          refine tsum_congr fun p => ?_
          rw [prodCharge_eq_tsum, mul_add, add_comm]
      _ ≤ s * y T := by
          have := hy.2.2 T
          simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hc : s / ρ * (y T / u T) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hs hρ0) (ENNReal.div_ne_top hyT hT)
  have hle : ∑' x, w x * f x ≤ s / ρ * (y T / u T) * ∑' x, w x := by
    refine hsum.trans ?_
    rw [hW]
    calc s * y T = s / ρ * (y T / u T) * (ρ * u T) := by
          rw [mul_mul_mul_comm, ENNReal.div_mul_cancel hρ0 hρ, ENNReal.div_mul_cancel hT huT]
      _ ≤ _ := by gcongr
  obtain ⟨⟨p, S⟩, hw, hf⟩ := ENNReal.exists_ne_zero_le_of_tsum_mul_le hc hW0 hWt hle
  refine ⟨p, S, fun h0 => hw ?_, fun h0 => hw ?_, hf⟩
  · simp only [w, h0, Nat.cast_zero, mul_zero, zero_mul]
  · simp only [w, h0, mul_zero]

/-- **The threshold rate is at most every share scale of a path-divergent dial vector**: under at
most `bd` references per production, for a law and a charge whose sum along every infinite
production path is infinite, a dial vector at a share scale `𝔰` forces `ρ_1c(R) ≤ 𝔰` at every rule
`R`. -/
theorem boundedCollatzWielandt_le_of_isDialVector {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)),
      G.IsProductionPath R p → ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤)
    {s : ℝ≥0∞} {y : V → ℝ≥0∞} (hy : G.IsDialVector γ Q.rows s y) (R₀ : V) :
    G.boundedCollatzWielandt Q.rows R₀ ≤ s := by
  rcases eq_or_ne s ⊤ with rfl | hs
  · exact le_top
  rw [boundedCollatzWielandt_eq]
  refine boundedCollatzWielandt_le fun ρ u hu hui h => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hsr, hrρ⟩ := exists_between hlt
  have hr0 : r ≠ 0 := (pos_of_gt hsr).ne'
  have hrt : r ≠ ⊤ := hrρ.ne_top
  have hru : r • u ≤ G.meanMatrix Q.rows • u := fun j => by
    have := h j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    calc r * u j ≤ ρ * u j := by gcongr
      _ ≤ _ := this
  set C : ℝ≥0∞ := (bd : ℝ≥0∞) * (⨆ R, u R) + 1 with hCdef
  have hC0 : C ≠ 0 := by simp [hCdef]
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hu,
    ENNReal.one_ne_top⟩
  set θ := s / r with hθ
  have hθ1 : θ < 1 := (ENNReal.div_lt_iff (Or.inl hr0) (Or.inl hrt)).mpr (by rwa [one_mul])
  have step : ∀ T : {T : V // u T ≠ 0}, ∃ (p : G.Production T.1) (S : {T : V // u T ≠ 0}),
      G.mult T.1 p S.1 ≠ 0 ∧ y S.1 / u S.1 + γ T.1 p / C ≤ θ * (y T.1 / u T.1) := fun T => by
    obtain ⟨p, S, hpS, huS, hle⟩ := exists_spine_step hbd Q hs hy hr0 hrt hu hru T.2
    exact ⟨p, ⟨S, huS⟩, hpS, hle⟩
  choose P N hN using step
  let seq : ℕ → {T : V // u T ≠ 0} := fun n => N^[n] ⟨R₀, hui⟩
  have hseq : ∀ n, seq (n + 1) = N (seq n) := fun n => Function.iterate_succ_apply' N n _
  set φ₀ := y R₀ / u R₀
  have hφ : ∀ n, y (seq n).1 / u (seq n).1 ≤ θ ^ n * φ₀ := by
    intro n
    induction n with
    | zero => simp [seq, φ₀]
    | succ n ih =>
      rw [hseq, pow_succ, mul_comm (θ ^ n) θ, mul_assoc]
      exact (le_self_add.trans (hN (seq n)).2).trans (by gcongr)
  have hγle : ∀ n, (γ (seq n).1 (P (seq n)) : ℝ≥0∞) ≤ C * φ₀ * θ ^ n := by
    intro n
    have h1 : (γ (seq n).1 (P (seq n)) : ℝ≥0∞) / C ≤ θ * (θ ^ n * φ₀) :=
      (le_add_self.trans (hN (seq n)).2).trans (by gcongr; exact hφ n)
    rw [ENNReal.div_le_iff hC0 hCt] at h1
    calc (γ (seq n).1 (P (seq n)) : ℝ≥0∞) ≤ θ * (θ ^ n * φ₀) * C := h1
      _ ≤ 1 * (θ ^ n * φ₀) * C := by gcongr
      _ = C * φ₀ * θ ^ n := by ring
  have hpath : G.IsProductionPath (fun n => (seq n).1) fun n => P (seq n) := fun n => by
    simp only [hseq]
    exact (hN (seq n)).1
  have hdiv := hγ _ _ hpath
  have hφ₀ : φ₀ ≠ ⊤ := ENNReal.div_ne_top (hy.2.1 R₀) hui
  refine absurd hdiv (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hγle))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt hφ₀)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hθ1).ne')

/-- **The threshold rate is at most the least share scale of the path-divergent class**: under at
most `bd` references per production, for a law, `ρ_1c(R) ≤ 𝔰*_{PD}` at every rule `R`. -/
theorem boundedCollatzWielandt_le_leastShareScale_pathDivergentChargeClass {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) (R₀ : V) :
    G.boundedCollatzWielandt Q.rows R₀ ≤ G.leastShareScale G.pathDivergentChargeClass Q.rows :=
  le_leastShareScale fun _ _ _ _ _ hC hy =>
    boundedCollatzWielandt_le_of_isDialVector hbd Q hC.2 hy R₀

/-! ### What no share scale separates -/

/-- **The share scale of a solved pair over a law is a function of its mean matrix and its charge
per node**: at a positive charge, for a solved pair `(m, y)` whose pricing output is the law `Q`,
`ms_R(m) = (d^γ_Q(R) + (M_Q y)(R))/y(R)` at every rule. -/
theorem IsSolvedPair.shareScale_eq_of_pricingOutput_eq {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞}
    (h : G.IsSolvedPair γ m y) {Q : G.ProperLaw} (hQ : G.pricingOutput γ m y = Q.rows) (R : V) :
    G.shareScale m R = (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y) R / y R := by
  have hlaw : h.solved.pricedLaw = Q := by
    ext R p
    exact congrFun (congrFun hQ R) p
  have hm : G.lawFamily γ Q y = m := by
    rw [← hlaw]
    exact h.solved.lawFamily_pricedLaw hγ
  rw [← hm, shareScale_lawFamily]

/-- **Laws with one mean matrix and one charge per node have the same share scales along their
families**: at every `y` and every rule, with no other hypothesis. -/
theorem shareScale_lawFamily_eq_of_meanMatrix_eq_of_chargePerNode_eq
    {γ : ∀ R, G.Production R → ℝ≥0} {Q Q' : G.ProperLaw}
    (hM : G.meanMatrix Q.rows = G.meanMatrix Q'.rows)
    (hd : G.chargePerNode γ Q.rows = G.chargePerNode γ Q'.rows) (y : V → ℝ≥0∞) :
    G.shareScale (G.lawFamily γ Q y) = G.shareScale (G.lawFamily γ Q' y) := by
  funext R
  rw [shareScale_lawFamily, shareScale_lawFamily, hM, hd]

/-- **No share scale of a solved pair separates two laws with one mean matrix and one charge per
node**: at a positive charge, every solved pair `(m, y)` with output `Q` has a solved pair `(m', y)`
at the same `y` with output `Q'` (strictly positive) and the same share scale at every rule. -/
theorem exists_isSolvedPair_shareScale_eq_of_meanMatrix_eq_of_chargePerNode_eq
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {Q Q' : G.ProperLaw}
    (hQ' : IsPositiveLaw Q') (hM : G.meanMatrix Q.rows = G.meanMatrix Q'.rows)
    (hd : G.chargePerNode γ Q.rows = G.chargePerNode γ Q'.rows)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsSolvedPair γ m y)
    (hQ : G.pricingOutput γ m y = Q.rows) :
    ∃ m', G.IsSolvedPair γ m' y ∧ G.pricingOutput γ m' y = Q'.rows ∧
      G.shareScale m' = G.shareScale m := by
  obtain ⟨hp, hout⟩ := lawFamily_prices hγ hQ' h.solved.pos h.solved.ne_top
  refine ⟨_, hp, hout, ?_⟩
  funext R
  rw [h.shareScale_eq_of_pricingOutput_eq hγ hQ R, shareScale_lawFamily, hM, hd]

end CountableSkeleton

end PricedGrammars
