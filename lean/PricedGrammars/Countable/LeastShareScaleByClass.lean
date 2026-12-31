/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Classical.NonnegKernel.Subinvariant
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.Finishing

/-!
# The least share scale by class of charge: the local rate and the global rate

For a row function `Q` with mean matrix `M_Q` and charge per node `d^γ_Q`, a dial vector at share
scale `𝔰` is a finite positive `y` with `d^γ_Q + M_Q y ≤ 𝔰 y`, and the least share scale over a
class of charges is the infimum of the share scales in `(0, ∞)` at which one exists. This module
identifies the least share scale of four classes with three rates of `M_Q`, and bounds that of a
fifth:
* over the nonnegative functions in place of the charge, and over the positive charges, it is the
  local rate `ρ_loc` (the convergence norm of `M_Q`); over the former it is attained at a finite
  local rate, over the positive charges, at a finite one, exactly when `M_Q` is R-transient;
* over the floored charges it is the global rate `ρ_glob`, attained, at a finite global rate,
  exactly when the global rate is, and the unit charge realises it; at charges in `[γ_min, γ_max]`
  the discounted expected charge is finite exactly above the global rate or at an attained global
  rate;
* over the charges in `[γ_min, γ_max]` with bounded vectors it is the bounded spectral radius
  `ρ_∞` (`∞` where the mean matrix has unbounded row sums), never attained;
* the least share scale of the path-divergent class is at most `ρ_glob`;
* the local rate is at most one exactly when there is a dial vector at share scale one at a
  nonnegative function in place of the charge, exactly when some finite positive `y` has
  `M_Q y ≤ y`.

## Main results

* `CountableSkeleton.leastShareScale_nonnegFunClass_eq_localRate`,
  `CountableSkeleton.isLeastShareScaleAttained_nonnegFunClass` — irreducible `M_Q` (any row
  function): `𝔰*_{≥0} = ρ_loc`; attained at a finite local rate.
* `CountableSkeleton.not_isLeastShareScaleAttained_of_localRate_eq_top` — at an infinite local
  rate no least share scale bounded below by it is attained.
* `CountableSkeleton.leastShareScale_positiveChargeClass_eq_localRate` — a law with irreducible
  `M_Q`: `𝔰*_{>0} = ρ_loc`.
* `CountableSkeleton.isRTransient_of_isLeastShareScaleAttained_positiveChargeClass`,
  `CountableSkeleton.isLeastShareScaleAttained_positiveChargeClass_of_isRTransient`,
  `CountableSkeleton.isLeastShareScaleAttained_positiveChargeClass_iff` — attainment over the
  positive charges iff R-transience, at a finite local rate (the second direction on countably many
  rules).
* `CountableSkeleton.exists_isDialVector_eq_of_treeLawVisitation_ne_top` — a law with irreducible
  `M_Q`, at a share scale `𝔰 ∈ (0, ∞)` where the tree-law visitation of `𝔰⁻¹ M_Q` is finite, a
  rule-constant positive charge with a finite positive solved charge of share scale exactly `𝔰`
  (countably many rules).
* `CountableSkeleton.leastShareScale_flooredChargeClass_eq_globalRate`,
  `CountableSkeleton.isLeastShareScaleAttained_flooredChargeClass_iff` — a law where every rule has
  finitely many productions with irreducible `M_Q`: `𝔰*_fl = ρ_glob`, attained iff the global rate
  is attained (finite rate); the unit charge realises every share scale above it
  (`exists_unitCharge_isDialVector`).
* `CountableSkeleton.discountedExpectedCharge_ne_top_iff` — charges in `[γ_min, γ_max]`, a law where
  every rule has finitely many productions, `𝔰 ∈ (0, ∞)`: `Γ̄^{γ,𝔰}_Q(R) < ∞` iff `𝔰 > ρ_glob(R)` or
  `𝔰 = ρ_glob(R)` attained.
* `CountableSkeleton.leastShareScale_boundedChargeClass_eq_boundedSpectralRadius`,
  `CountableSkeleton.not_isLeastShareScaleAttained_boundedChargeClass` — a law (no other
  hypothesis): `𝔰*_bd = ρ_∞`, never attained;
  `CountableSkeleton.boundedSpectralRadius_lt_of_isDialVector` — the share scale in `(0, ∞)` of
  every bounded dial vector at a charge in `[γ_min, γ_max]` lies strictly above `ρ_∞`.
* `CountableSkeleton.leastShareScale_pathDivergentChargeClass_le_globalRate` — a law where every
  rule has finitely many productions with irreducible `M_Q`: `𝔰*_{PD} ≤ ρ_glob`.
* `CountableSkeleton.leastShareScale_chain` — the inclusions of the classes order their least
  share scales; `CountableSkeleton.localRate_le_globalRate_of_leastShareScale`,
  `CountableSkeleton.globalRate_le_boundedSpectralRadius_of_leastShareScale` read `ρ_loc ≤ ρ_glob
  ≤ ρ_∞` from them.
* `CountableSkeleton.localRate_le_one_iff_exists_isDialVector`,
  `CountableSkeleton.localRate_le_one_iff_exists_meanMatrix_smul_le`,
  `CountableSkeleton.meanMatrix_smul_firstPassageVector_le_self` — the local criterion at share
  scale one, for irreducible `M_Q`, with the first-passage masses as the vector.

## Modeling decisions

* **Hypotheses as used.** Irreducibility of `M_Q` is a hypothesis of every identification with the
  local or the global rate; the identifications over the nonnegative functions in place of the
  charge need no law; over positive and floored charges the rows are a law (the charge per node of a
  rule-constant charge is that constant). Finite row sums of `M_Q` enter only through the generation
  means `(M_Q^n 𝟙)(R)`. Strict positivity and productivity are not used.
* **Countably many rules.** The attaining charge at an R-transient local rate is built from an
  enumeration of the rules (`[Countable V]`), as the countable skeleton has countably many rules.
* **Attainment at a finite rate.** A least share scale is attained only at a finite share scale;
  at an infinite local rate the least share scale is `∞` and no class attains it.

## Scope

The threshold rate `ρ_1c` (the supremum of the lower bracket over bounded solved charges), the lower
bound `ρ_1c ≤ 𝔰*_{PD}` and the local survival criterion are not treated here.

Above the local rate, for a law with irreducible `M_Q` on countably many rules, a rule-constant
positive charge solved at share scale exactly `𝔰` is proved to exist
(`CountableSkeleton.exists_isDialVector_eq_of_localRate_lt`); the charge and the dial vector are not
given in closed form in the statement. The unit charge is shown to realise a share scale above the
global rate; at the global rate itself the statement is the attainment criterion.

## Tags

countable skeleton, dial, least share scale, local rate, global rate, R-transient, convergence norm
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Dial vectors and the mean matrix -/

/-- The charge per node of the zero function in place of the charge vanishes. -/
theorem chargePerNode_zeroFun (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargePerNode (fun _ _ => 0) Q = 0 := by
  funext R
  simp [chargePerNode_apply]

/-- A dial vector at share scale `𝔰` is subinvariant for `𝔰⁻¹ M_Q`: `M_Q y ≤ 𝔰 y`. -/
theorem IsDialVector.meanMatrix_smul_le {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsDialVector γ Q s y) :
    G.meanMatrix Q • y ≤ s • y :=
  le_add_self.trans h.2.2

/-- **At the zero function in place of the charge a dial vector is a finite positive subinvariant
vector.** -/
theorem isDialVector_zeroFun_iff {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞}
    {y : V → ℝ≥0∞} :
    G.IsDialVector (fun _ _ => 0) Q s y ↔
      (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧ G.meanMatrix Q • y ≤ s • y := by
  rw [IsDialVector, chargePerNode_zeroFun, zero_add]

/-- **The local rate is at most every share scale with a dial vector.** -/
theorem localRate_le_of_isDialVector {γ : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsDialVector γ Q s y)
    (o : V) : G.localRate Q o ≤ s :=
  convergenceNorm_le_of_smul_le h.meanMatrix_smul_le (h.1 o).ne' (h.2.1 o)

/-- **The local rate is at most the least share scale of every class.** -/
theorem localRate_le_leastShareScale (C : G.ChargeClass) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (o : V) : G.localRate Q o ≤ G.leastShareScale C Q :=
  le_leastShareScale fun _ _ _ _ _ _ hy => localRate_le_of_isDialVector hy o

/-- A least share scale at `∞` is not attained. -/
theorem not_isLeastShareScaleAttained_of_eq_top {C : G.ChargeClass}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (h : G.leastShareScale C Q = ⊤) :
    ¬ G.IsLeastShareScaleAttained C Q :=
  fun ha => ha.2.1 h

/-- **At an infinite local rate no least share scale is attained**, whatever the class: the least
share scale is at least the local rate. -/
theorem not_isLeastShareScaleAttained_of_localRate_eq_top (C : G.ChargeClass)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {o : V} (h : G.localRate Q o = ⊤) :
    ¬ G.IsLeastShareScaleAttained C Q :=
  not_isLeastShareScaleAttained_of_eq_top (top_le_iff.mp (h ▸ localRate_le_leastShareScale C Q o))

/-! ### Nonnegative functions in place of the charge -/

/-- **A class that contains the zero function in place of the charge, with every vector, has least
share scale at most the local rate**, for an irreducible mean matrix. -/
theorem leastShareScale_le_localRate_of_zero {C : G.ChargeClass}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hK : (G.meanMatrix Q).IsIrreducible) (o : V)
    (hC : ∀ y, C (fun _ _ => 0) y) : G.leastShareScale C Q ≤ G.localRate Q o := by
  refine le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  obtain ⟨x, hx0, hxt, hx⟩ := hK.exists_smul_le_of_lt hr hrt
  exact leastShareScale_le (pos_of_gt hr) hrt (hC x)
    (isDialVector_zeroFun_iff.mpr ⟨fun R => pos_iff_ne_zero.mpr (hx0 R), hxt, hx⟩)

/-- **Over the nonnegative functions in place of the charge the least share scale is the local
rate** (irreducible mean matrix; any row function). -/
theorem leastShareScale_nonnegFunClass_eq_localRate {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) (o : V) :
    G.leastShareScale G.nonnegFunClass Q = G.localRate Q o :=
  le_antisymm (leastShareScale_le_localRate_of_zero hK o fun _ => trivial)
    (localRate_le_leastShareScale _ Q o)

/-- **Over the nonnegative functions in place of the charge the least share scale is attained at a
finite local rate** (the first-passage masses at the zero function in place of the charge). Here
`G.meanMatrix Q` is irreducible. -/
theorem isLeastShareScaleAttained_nonnegFunClass {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) {o : V} (hρ : G.localRate Q o ≠ ⊤) :
    G.IsLeastShareScaleAttained G.nonnegFunClass Q := by
  rw [IsLeastShareScaleAttained, leastShareScale_nonnegFunClass_eq_localRate hK o]
  refine ⟨pos_iff_ne_zero.mpr (hK.convergenceNorm_ne_zero o), hρ, fun _ _ => 0,
    firstPassageVector (G.meanMatrix Q) o (G.localRate Q o)⁻¹, trivial,
    isDialVector_zeroFun_iff.mpr ⟨fun R => pos_iff_ne_zero.mpr (hK.firstPassageVector_ne_zero
      hρ R), hK.firstPassageVector_ne_top o, hK.smul_firstPassageVector_le hρ⟩⟩

/-! ### Positive charges -/

/-- **Over the positive charges the least share scale is the local rate**, for a law with an
irreducible mean matrix: below a finite `𝔰` above `ρ_loc` a subinvariant vector at an intermediate
scale leaves a positive slack, paid by a rule-constant positive charge. -/
theorem leastShareScale_positiveChargeClass_eq_localRate (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.leastShareScale G.positiveChargeClass Q.rows = G.localRate Q.rows o := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_)
    (localRate_le_leastShareScale _ _ o)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  obtain ⟨r', hr', hr'r⟩ := exists_between hr
  have hr't : r' ≠ ⊤ := ne_top_of_lt hr'r
  obtain ⟨x, hx0, hxt, hx⟩ := hK.exists_smul_le_of_lt hr' hr't
  have hgap : r - r' ≠ 0 := (tsub_pos_of_lt hr'r).ne'
  have hgapt : r - r' ≠ ⊤ := ENNReal.sub_ne_top hrt
  set γ : ∀ R, G.Production R → ℝ≥0 := fun R _ => ((r - r') * x R).toNNReal
  have hγ : ∀ R (p : G.Production R), (γ R p : ℝ≥0∞) = (r - r') * x R := fun R _ =>
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top hgapt (hxt R))
  have hd : G.chargePerNode γ Q.rows = fun R => (r - r') * x R := by
    funext R
    rw [chargePerNode_apply]
    simp_rw [hγ, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hpos : G.IsPositiveCharge γ := fun R p => by
    rw [← ENNReal.coe_pos, hγ R p]
    exact ENNReal.mul_pos hgap (hx0 R)
  refine leastShareScale_le (pos_of_gt hr) hrt hpos
    ⟨fun R => pos_iff_ne_zero.mpr (hx0 R), hxt, fun R => ?_⟩
  rw [hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (r - r') * x R + (G.meanMatrix Q.rows • x) R ≤ (r - r') * x R + r' * x R :=
        add_le_add_right (by simpa using hx R) _
    _ = r * x R := by rw [← add_mul, tsub_add_cancel_of_le hr'r.le]

/-- **Attainment over the positive charges forces R-transience**: at an R-recurrent finite local
rate a dial vector at `ρ_loc` is `ρ_loc`-invariant, leaving no room for a positive charge per node.
Here `G.meanMatrix Q.rows` is irreducible. -/
theorem isRTransient_of_isLeastShareScaleAttained_positiveChargeClass (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V)
    (h : G.IsLeastShareScaleAttained G.positiveChargeClass Q.rows) :
    (G.meanMatrix Q.rows).IsRTransient o := by
  rw [IsLeastShareScaleAttained, leastShareScale_positiveChargeClass_eq_localRate Q hK o] at h
  obtain ⟨-, hρ, γ, y, hγ, hy⟩ := h
  by_contra hrec
  have heq := hK.smul_eq_of_smul_le hρ hrec hy.2.1 hy.meanMatrix_smul_le
  have hle := hy.2.2 o
  rw [Pi.add_apply, heq, Pi.smul_apply] at hle
  have hfin : (G.localRate Q.rows o • y) o ≠ ⊤ := by
    rw [Pi.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top hρ (hy.2.1 o)
  have h0 : G.chargePerNode γ Q.rows o = 0 := by
    have h1 : G.chargePerNode γ Q.rows o + (G.localRate Q.rows o • y) o ≤
        0 + (G.localRate Q.rows o • y) o := by
      rw [zero_add]; exact hle
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hfin).1 h1)
  exact (chargePerNode_pos hγ Q o).ne' h0

/-- **A rule-constant positive charge solved at share scale exactly `𝔰`**: for a law with an
irreducible mean matrix on countably many rules, at a share scale `𝔰 ∈ (0, ∞)` where the tree-law
visitation of `𝔰⁻¹ M_Q` is finite at `(o, o)`, there are a rule-constant positive charge `γ` and a
finite positive `y` with `d^γ_Q + M_Q y = 𝔰 y`. -/
theorem exists_isDialVector_eq_of_treeLawVisitation_ne_top [Countable V] (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (o : V)
    (hG : (s⁻¹ • G.meanMatrix Q.rows).green o o ≠ ⊤) :
    ∃ γ : ∀ R, G.Production R → ℝ≥0, G.IsPositiveCharge γ ∧
      (∀ R (p q : G.Production R), γ R p = γ R q) ∧ ∃ y, G.IsDialVector γ Q.rows s y ∧
        G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y := by
  set K := G.meanMatrix Q.rows
  set K' : NonnegKernel V := s⁻¹ • K
  have hsi : s⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hs
  have hK' : K'.IsIrreducible := hK.smul hsi
  have hGfin : ∀ S, K'.green o S ≠ ⊤ := fun S h => hG ((hK'.green_eq_top_iff o S o o).1 h)
  have hGpos : ∀ S, K'.green o S ≠ 0 := fun S h => by
    obtain ⟨n, hn⟩ := hK'.exists_pow_apply_ne_zero o S
    rw [green_apply, ENNReal.tsum_eq_zero] at h
    exact hn (h n)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  set w : V → ℝ≥0∞ := fun S => 2⁻¹ ^ e S
  set f : V → ℝ≥0∞ := fun S => w S / K'.green o S
  have hw0 : ∀ S, w S ≠ 0 := fun S => pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hwt : ∀ S, w S ≠ ⊤ := fun S => ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  have hft : ∀ S, f S ≠ ⊤ := fun S => ENNReal.div_ne_top (hwt S) (hGpos S)
  have hf0 : ∀ S, f S ≠ 0 := fun S => ENNReal.div_ne_zero.mpr ⟨hw0 S, hGfin S⟩
  set γ : ∀ R, G.Production R → ℝ≥0 := fun R _ => (f R).toNNReal
  have hγ : ∀ R (p : G.Production R), (γ R p : ℝ≥0∞) = f R := fun R _ =>
    ENNReal.coe_toNNReal (hft R)
  have hd : G.chargePerNode γ Q.rows = f := by
    funext R
    rw [chargePerNode_apply]
    simp_rw [hγ, ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hpos : G.IsPositiveCharge γ := fun R p => by
    rw [← ENNReal.coe_pos, hγ R p]
    exact pos_iff_ne_zero.mpr (hf0 R)
  set y := G.discountedExpectedCharge γ Q.rows s
  have heq : G.chargePerNode γ Q.rows + K • y = s • y :=
    (isLeast_discountedExpectedCharge γ Q.rows hs0 hs).1
  have hyo : y o ≠ ⊤ := by
    have hy : y = K'.green • (s⁻¹ • f) := by
      rw [green_smul, ← hd]; rfl
    have hsum : ∑' S, w S ≤ 2 := by
      calc ∑' S, w S ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
            ENNReal.tsum_comp_le_tsum_of_injective he fun n => (2⁻¹ : ℝ≥0∞) ^ n
        _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    rw [hy, smul_apply]
    have hterm : ∀ S, K'.green o S * (s⁻¹ • f) S = s⁻¹ * w S := fun S => by
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ENNReal.mul_div_cancel (hGpos S) (hGfin S)]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0)
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hsum)
  have hsub : K • y ≤ s • y := heq ▸ le_add_self
  have hyt : ∀ R, y R ≠ ⊤ := fun R hR => by
    obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero o R
    have h1 : (K ^ n) o R * y R ≤ (s ^ n • y) o :=
      (ENNReal.le_tsum (f := fun j => (K ^ n) o j * y j) R).trans
        (pow_smul_le_pow_smul_of_smul_le hsub n o)
    rw [hR, ENNReal.mul_top hn, Pi.smul_apply, smul_eq_mul, top_le_iff] at h1
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hs) hyo h1
  have hyp : ∀ R, 0 < y R := fun R => by
    refine pos_iff_ne_zero.mpr fun h0 => hf0 R ?_
    have h2 := congrFun heq R
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, hd] at h2
    exact (add_eq_zero.mp h2).1
  exact ⟨γ, hpos, fun _ _ _ => rfl, y, ⟨hyp, hyt, heq.le⟩, heq⟩

/-- **Above the local rate a rule-constant positive charge is solved at share scale exactly
`𝔰`** (countably many rules, a law with an irreducible mean matrix, `ρ_loc < 𝔰 < ∞`). -/
theorem exists_isDialVector_eq_of_localRate_lt [Countable V] (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) {s : ℝ≥0∞}
    (hρs : G.localRate Q.rows o < s) (hs : s ≠ ⊤) :
    ∃ γ : ∀ R, G.Production R → ℝ≥0, G.IsPositiveCharge γ ∧
      (∀ R (p q : G.Production R), γ R p = γ R q) ∧ ∃ y, G.IsDialVector γ Q.rows s y ∧
        G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • y = s • y := by
  refine exists_isDialVector_eq_of_treeLawVisitation_ne_top Q hK (pos_of_gt hρs).ne' hs o ?_
  rw [green_smul_apply_self_eq_evalENNReal]
  exact evalENNReal_transitionSeries_self_ne_top_of_lt _ o (ENNReal.inv_lt_inv.mpr hρs)

/-- **At an R-transient finite local rate the least share scale over the positive charges is
attained** (countably many rules, a law with an irreducible mean matrix). -/
theorem isLeastShareScaleAttained_positiveChargeClass_of_isRTransient [Countable V]
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hρ : G.localRate Q.rows o ≠ ⊤) (ht : (G.meanMatrix Q.rows).IsRTransient o) :
    G.IsLeastShareScaleAttained G.positiveChargeClass Q.rows := by
  have hρ0 : G.localRate Q.rows o ≠ 0 := hK.convergenceNorm_ne_zero o
  rw [IsLeastShareScaleAttained, leastShareScale_positiveChargeClass_eq_localRate Q hK o]
  refine ⟨pos_iff_ne_zero.mpr hρ0, hρ, ?_⟩
  obtain ⟨γ, hγ, -, y, hy, -⟩ := exists_isDialVector_eq_of_treeLawVisitation_ne_top Q hK hρ0 hρ o
      (by
    rw [green_smul_apply_self_eq_evalENNReal]
    have := ht
    rwa [IsRTransient, ConvergesAtRadius, radiusENNReal_transitionSeries] at this)
  exact ⟨γ, y, hγ, hy⟩

/-- **Over the positive charges the least share scale is attained iff the mean matrix is
R-transient**, at a finite local rate (countably many rules, a law with an irreducible mean
matrix). -/
theorem isLeastShareScaleAttained_positiveChargeClass_iff [Countable V] (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hρ : G.localRate Q.rows o ≠ ⊤) :
    G.IsLeastShareScaleAttained G.positiveChargeClass Q.rows ↔
      (G.meanMatrix Q.rows).IsRTransient o :=
  ⟨isRTransient_of_isLeastShareScaleAttained_positiveChargeClass Q hK o,
    isLeastShareScaleAttained_positiveChargeClass_of_isRTransient Q hK hρ⟩

/-! ### Floored charges -/

/-- **Where every rule has finitely many productions the generation means of a law are finite.** -/
theorem pow_smul_one_ne_top_of_hasFiniteProductions (hrow : G.HasFiniteProductions) (Q :
    G.ProperLaw) (n : ℕ)
    (R : V) : (G.meanMatrix Q.rows ^ n • fun _ => (1 : ℝ≥0∞)) R ≠ ⊤ := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul _ n _).2, meanMatrix_smul_apply]
    have := hrow R
    have : Fintype (G.Production R) := Fintype.ofFinite _
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ih S))

/-- **The discounted expected charge at the unit charge** is `𝔰⁻¹` times the row-sum series of
the mean matrix at `𝔰⁻¹`, for a law. -/
theorem discountedExpectedCharge_unitCharge_apply (Q : G.ProperLaw) (s : ℝ≥0∞) (R : V) :
    G.discountedExpectedCharge G.unitCharge Q.rows s R =
      s⁻¹ * evalENNReal ((G.meanMatrix Q.rows).rowSumSeries R) s⁻¹ := by
  rw [discountedExpectedCharge_apply, chargePerNode_unitCharge, evalENNReal_apply,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff_rowSumSeries, pow_succ]
  change _ * (G.meanMatrix Q.rows ^ n • fun _ => (1 : ℝ≥0∞)) R = _
  ring

/-- **The discounted expected charge is monotone in the charge per node**: a charge per node at most
`c` times another gives a discounted expected charge at most `c` times the other's. -/
theorem discountedExpectedCharge_le_mul_of_chargePerNode_le {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (s : ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ R, G.chargePerNode γ Q R ≤ c * G.chargePerNode γ' Q R) (R : V) :
    G.discountedExpectedCharge γ Q s R ≤ c * G.discountedExpectedCharge γ' Q s R := by
  rw [discountedExpectedCharge_apply, discountedExpectedCharge_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hle : G.meanMatrix Q ^ n • G.chargePerNode γ Q ≤
      c • (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) := by
    rw [smul_comm]
    exact smul_mono_right _ fun R => h R
  calc s⁻¹ ^ (n + 1) * (G.meanMatrix Q ^ n • G.chargePerNode γ Q) R
      ≤ s⁻¹ ^ (n + 1) * (c * (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) R) := by
        gcongr; exact hle R
    _ = c * (s⁻¹ ^ (n + 1) * (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) R) := by ring

/-- For a law, a charge floor `c` gives the charge per node at least `c` times the unit charge's. -/
theorem chargePerNode_ge_of_floor (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0} {c : ℝ≥0}
    (hc : ∀ R (p : G.Production R), c ≤ γ R p) (R : V) :
    (c : ℝ≥0∞) * G.chargePerNode G.unitCharge Q.rows R ≤ G.chargePerNode γ Q.rows R := by
  rw [chargePerNode_unitCharge, Pi.one_apply, mul_one, chargePerNode_apply,
    ← mul_one (c : ℝ≥0∞), ← Q.tsum_rows R, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun p => by
    rw [mul_comm]; gcongr; exact hc R p

/-- For a law, a charge bounded by `C` gives the charge per node at most `C` times the unit
charge's. -/
theorem chargePerNode_le_of_ceiling (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0}
    {C : ℝ≥0} (hC : ∀ R (p : G.Production R), γ R p ≤ C) (R : V) :
    G.chargePerNode γ Q.rows R ≤ (C : ℝ≥0∞) * G.chargePerNode G.unitCharge Q.rows R := by
  rw [chargePerNode_unitCharge, Pi.one_apply, mul_one, chargePerNode_apply,
    ← mul_one (C : ℝ≥0∞), ← Q.tsum_rows R, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun p => by
    rw [mul_comm (C : ℝ≥0∞)]; gcongr; exact hC R p

/-- **The discounted expected charge is monotone in the charge per node**, the lower form: a charge
per node at least `c` times another gives a discounted expected charge at least `c` times the
other's. -/
theorem mul_discountedExpectedCharge_le_of_mul_chargePerNode_le
    {γ γ' : ∀ R, G.Production R → ℝ≥0} {Q : ∀ R, G.Production R → ℝ≥0∞} (s : ℝ≥0∞)
    {c : ℝ≥0∞} (h : ∀ R, c * G.chargePerNode γ' Q R ≤ G.chargePerNode γ Q R) (R : V) :
    c * G.discountedExpectedCharge γ' Q s R ≤ G.discountedExpectedCharge γ Q s R := by
  rw [discountedExpectedCharge_apply, discountedExpectedCharge_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hle : c • (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) ≤
      G.meanMatrix Q ^ n • G.chargePerNode γ Q := by
    rw [smul_comm]
    exact smul_mono_right _ fun R => h R
  calc c * (s⁻¹ ^ (n + 1) * (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) R)
      = s⁻¹ ^ (n + 1) * (c * (G.meanMatrix Q ^ n • G.chargePerNode γ' Q) R) := by ring
    _ ≤ s⁻¹ ^ (n + 1) * (G.meanMatrix Q ^ n • G.chargePerNode γ Q) R := by
        gcongr; exact hle R

/-- **A dial vector at a floored charge makes the row-sum series converge at `𝔰⁻¹`**, for a law and
a share scale `𝔰 ∈ (0, ∞)`. -/
theorem evalENNReal_rowSumSeries_ne_top_of_isDialVector (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.HasChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) {y : V → ℝ≥0∞} (hy : G.IsDialVector γ Q.rows s y) (R : V) :
    evalENNReal ((G.meanMatrix Q.rows).rowSumSeries R) s⁻¹ ≠ ⊤ := by
  obtain ⟨c, hc0, hc⟩ := hγ
  have hle : (c : ℝ≥0∞) * G.discountedExpectedCharge G.unitCharge Q.rows s R ≤ y R :=
    (mul_discountedExpectedCharge_le_of_mul_chargePerNode_le s
      (fun R => chargePerNode_ge_of_floor Q hc R) R).trans
      ((isLeast_discountedExpectedCharge_of_le γ Q.rows hs0 hs).2 hy.2.2 R)
  rw [discountedExpectedCharge_unitCharge_apply] at hle
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hs),
    ENNReal.mul_top (by simp [hc0.ne']), top_le_iff] at hle
  exact hy.2.1 R hle

/-- **The share scale of a dial vector at a floored charge is at least the global rate**: for a law,
a dial vector at a share scale `𝔰 ∈ (0, ∞)` at a charge with a floor gives `ρ_glob(R) ≤ 𝔰` at every
rule. -/
theorem globalRate_le_of_isDialVector (Q : G.ProperLaw) {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.HasChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) {y : V → ℝ≥0∞}
    (hy : G.IsDialVector γ Q.rows s y) (R : V) : G.globalRate Q.rows R ≤ s := by
  have h := le_radiusENNReal_of_evalENNReal_ne_top
    (evalENNReal_rowSumSeries_ne_top_of_isDialVector Q hγ hs0 hs hy R)
  rw [radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.inv_le_inv] at h
  exact h

/-- **The unit charge is solved at every share scale where the row-sum series converge**: for a
law, at `𝔰 ∈ (0, ∞)` with `Σ_n 𝔰^{-n}(M_Q^n 𝟙)(R) < ∞` at every rule, the discounted expected
charge at the unit charge is a dial vector at `𝔰`. -/
theorem isDialVector_unitCharge_of_evalENNReal_ne_top (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (h : ∀ R, evalENNReal ((G.meanMatrix Q.rows).rowSumSeries R) s⁻¹ ≠ ⊤) :
    G.IsDialVector G.unitCharge Q.rows s
      (G.discountedExpectedCharge G.unitCharge Q.rows s) := by
  refine ⟨fun R => ?_, fun R => ?_, (isLeast_discountedExpectedCharge _ _ hs0 hs).1.le⟩
  · rw [discountedExpectedCharge_unitCharge_apply]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hs) fun h0 => ?_
    rw [evalENNReal_apply, ENNReal.tsum_eq_zero] at h0
    have := h0 0
    simp [coeff_rowSumSeries] at this
  · rw [discountedExpectedCharge_unitCharge_apply]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) (h R)

/-- **The unit charge realises every share scale above the global rate**: a law with finitely many
productions at every rule and an irreducible mean matrix, `ρ_glob < 𝔰 < ∞`. -/
theorem exists_unitCharge_isDialVector (hrow : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) {s : ℝ≥0∞}
    (hρs : G.globalRate Q.rows o < s) (hs : s ≠ ⊤) :
    G.IsDialVector G.unitCharge Q.rows s
      (G.discountedExpectedCharge G.unitCharge Q.rows s) := by
  refine isDialVector_unitCharge_of_evalENNReal_ne_top Q (pos_of_gt hρs).ne' hs fun R => ?_
  refine evalENNReal_ne_top_of_lt_radiusENNReal (fun n => ?_) ?_
  · rw [coeff_rowSumSeries]; exact pow_smul_one_ne_top_of_hasFiniteProductions hrow Q n R
  · rw [radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.inv_lt_inv]
    exact (hK.rowGrowthRate_eq R o).trans_lt hρs

/-- **Over the floored charges the least share scale is the global rate**: a law with finitely many
productions at every rule and an irreducible mean matrix. -/
theorem leastShareScale_flooredChargeClass_eq_globalRate (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.leastShareScale G.flooredChargeClass Q.rows = G.globalRate Q.rows o := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_)
    (le_leastShareScale fun s hs0 hs γ y hγ hy => globalRate_le_of_isDialVector Q hγ hs0.ne' hs
      hy o)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  exact leastShareScale_le (pos_of_gt hr) hrt hasChargeFloor_unitCharge
    (exists_unitCharge_isDialVector hrow Q hK o hr hrt)

/-- **Over the floored charges the least share scale is attained iff the global rate is
attained**, at a finite global rate: a law with finitely many productions at every rule and an
irreducible mean matrix. -/
theorem isLeastShareScaleAttained_flooredChargeClass_iff (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hρ : G.globalRate Q.rows o ≠ ⊤) :
    G.IsLeastShareScaleAttained G.flooredChargeClass Q.rows ↔
      G.IsGlobalRateAttained Q.rows o := by
  have hρ0 : G.globalRate Q.rows o ≠ 0 := fun h0 =>
    hK.convergenceNorm_ne_zero o (le_antisymm (h0 ▸ convergenceNorm_le_rowGrowthRate _ o)
      bot_le)
  rw [IsLeastShareScaleAttained, leastShareScale_flooredChargeClass_eq_globalRate hrow Q hK o,
    isGlobalRateAttained_iff, isRowGrowthRateAttained_iff]
  constructor
  · rintro ⟨-, -, γ, y, hγ, hy⟩
    exact evalENNReal_rowSumSeries_ne_top_of_isDialVector Q hγ hρ0 hρ hy o
  · intro h
    refine ⟨pos_iff_ne_zero.mpr hρ0, hρ, G.unitCharge, _, hasChargeFloor_unitCharge,
      isDialVector_unitCharge_of_evalENNReal_ne_top Q hρ0 hρ fun R => ?_⟩
    have hR := (hK.isRowGrowthRateAttained_iff o R).1 ((isRowGrowthRateAttained_iff _ o).2 h)
    rw [isRowGrowthRateAttained_iff, hK.rowGrowthRate_eq R o] at hR
    exact hR

/-- **At charges in `[γ_min, γ_max]` the discounted expected charge is finite exactly above the
global rate or at an attained global rate**: a law where every rule has finitely many productions,
`𝔰 ∈ (0, ∞)`. -/
theorem discountedExpectedCharge_ne_top_iff (hrow : G.HasFiniteProductions) (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ)
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (R : V) :
    G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ ↔
      G.globalRate Q.rows R < s ∨
        (G.globalRate Q.rows R = s ∧ G.IsGlobalRateAttained Q.rows R) := by
  obtain ⟨c, hc0, hc⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  set a := (G.meanMatrix Q.rows).rowSumSeries R
  have hcoef : ∀ n, coeff n a ≠ ⊤ := fun n => by
    rw [coeff_rowSumSeries]; exact pow_smul_one_ne_top_of_hasFiniteProductions hrow Q n R
  have hiff : G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ ↔ evalENNReal a s⁻¹ ≠ ⊤ := by
    have hlo := mul_discountedExpectedCharge_le_of_mul_chargePerNode_le s
      (fun R => chargePerNode_ge_of_floor Q hc R) R
    have hup := discountedExpectedCharge_le_mul_of_chargePerNode_le s
      (fun R => chargePerNode_le_of_ceiling Q hC R) R
    rw [discountedExpectedCharge_unitCharge_apply] at hlo hup
    constructor
    · intro h htop
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hs),
        ENNReal.mul_top (by simp [hc0.ne']), top_le_iff] at hlo
      exact h hlo
    · intro h
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) h)) hup
  rw [hiff, isGlobalRateAttained_iff, isRowGrowthRateAttained_iff, globalRate_eq]
  have hrad : radiusENNReal a = ((G.meanMatrix Q.rows).rowGrowthRate R)⁻¹ := by
    rw [radiusENNReal, rowGrowthRate_eq_coeffGrowthRate]
  constructor
  · intro h
    have hle := le_radiusENNReal_of_evalENNReal_ne_top h
    rw [hrad, ENNReal.inv_le_inv] at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by rw [heq]; exact h⟩
  · rintro (hlt | ⟨heq, hatt⟩)
    · exact evalENNReal_ne_top_of_lt_radiusENNReal hcoef
        (by rw [hrad, ENNReal.inv_lt_inv]; exact hlt)
    · rw [← heq]; exact hatt

/-! ### Charges in `[γ_min, γ_max]` with bounded vectors -/

/-- **The share scale of a dial vector of the class `bd` lies strictly above the bounded spectral
radius**: for a law, a bounded dial vector at a share scale `𝔰 ∈ (0, ∞)` at a charge in
`[γ_min, γ_max]` forces `ρ_∞ < 𝔰`. -/
theorem boundedSpectralRadius_lt_of_isDialVector (Q : G.ProperLaw)
    {γ : ∀ R, G.Production R → ℝ≥0} {y : V → ℝ≥0∞} (hC : G.boundedChargeClass γ y) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤) (hy : G.IsDialVector γ Q.rows s y) :
    G.boundedSpectralRadius Q.rows < s := by
  obtain ⟨⟨c, hc0, hc⟩, -, B₀, hB₀⟩ := hC
  set B : ℝ≥0 := B₀ + 1
  have hB : ∀ R, y R ≤ B := fun R => (hB₀ R).trans (by simp [B])
  set K := G.meanMatrix Q.rows
  have hd : ∀ R, (c : ℝ≥0∞) ≤ G.chargePerNode γ Q.rows R := fun R => by
    simpa [chargePerNode_unitCharge] using chargePerNode_ge_of_floor Q hc R
  have hc0' : (c : ℝ≥0∞) ≠ 0 := by simp [hc0.ne']
  -- the vector is bounded below by `c / s`
  have hlow : ∀ R, (c : ℝ≥0∞) / s ≤ y R := fun R => by
    rw [ENNReal.div_le_iff hs0 hs, mul_comm]
    have := hy.2.2 R
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (hd R).trans (le_self_add.trans this)
  have hB0 : (B : ℝ≥0∞) ≠ 0 := by simp [B]
  set δ : ℝ≥0∞ := (c : ℝ≥0∞) / B
  have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hc0', ENNReal.coe_ne_top⟩
  have hδy : ∀ R, δ * y R ≤ c := fun R =>
    (mul_le_mul' le_rfl (hB R)).trans (ENNReal.div_mul_cancel hB0 ENNReal.coe_ne_top).le
  have hsub : K • y ≤ (s - δ) • y := fun R => by
    have h1 := hy.2.2 R
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.sub_mul fun _ _ => hy.2.1 R]
    exact ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hδy R))
      ((add_le_add_left ((hδy R).trans (hd R)) ((K • y) R)).trans h1)
  set t := s - δ
  have hts : t < s := ENNReal.sub_lt_self hs hs0 hδ0
  have ha0 : (c : ℝ≥0∞) / s ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hc0', hs⟩
  set A : ℝ≥0∞ := ((c : ℝ≥0∞) / s)⁻¹ * B
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0) ENNReal.coe_ne_top
  have hnorm : ∀ n, linftyNorm (K ^ n) ≤ A * t ^ n := fun n => by
    rw [linftyNorm_pow_eq_iSup]
    refine iSup_le fun R => ?_
    have h1 : ((c : ℝ≥0∞) / s) • (K ^ n • fun _ => (1 : ℝ≥0∞)) ≤ K ^ n • y := by
      rw [smul_comm]
      exact smul_mono_right _ fun R => by simpa using hlow R
    have h2 := (h1 R).trans (pow_smul_le_pow_smul_of_smul_le hsub n R)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h2
    calc (K ^ n • fun _ => (1 : ℝ≥0∞)) R
        = ((c : ℝ≥0∞) / s)⁻¹ * ((c : ℝ≥0∞) / s * (K ^ n • fun _ => (1 : ℝ≥0∞)) R) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 (ENNReal.div_ne_top ENNReal.coe_ne_top hs0),
            one_mul]
      _ ≤ ((c : ℝ≥0∞) / s)⁻¹ * (t ^ n * y R) := by gcongr
      _ ≤ ((c : ℝ≥0∞) / s)⁻¹ * (t ^ n * B) := by gcongr; exact hB R
      _ = A * t ^ n := by ring
  have hK : linftyNorm K ≠ ⊤ := by
    have := hnorm 1
    rw [pow_one, pow_one] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hA (ne_top_of_lt hts)) this
  rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius hK]
  exact (linftySpectralRadius_le_of_linftyNorm_pow_le hA hnorm).trans_lt hts

/-- **Every finite share scale above the bounded spectral radius has a bounded dial vector at the
unit charge**: for a law, `ρ_∞ < 𝔰 < ∞` (the Neumann series in `ℓ∞`). -/
theorem exists_boundedChargeClass_isDialVector (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hρs : G.boundedSpectralRadius Q.rows < s) (hs : s ≠ ⊤) :
    G.boundedChargeClass G.unitCharge (G.discountedExpectedCharge G.unitCharge Q.rows s) ∧
      G.IsDialVector G.unitCharge Q.rows s (G.discountedExpectedCharge G.unitCharge Q.rows s) := by
  set K := G.meanMatrix Q.rows
  have hs0 : s ≠ 0 := (pos_of_gt hρs).ne'
  have hK : linftyNorm K ≠ ⊤ := fun h => by
    rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_top h] at hρs
    exact not_top_lt hρs
  rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius hK,
    linftySpectralRadius, iInf_lt_iff] at hρs
  obtain ⟨n, hn⟩ := hρs
  set K' : NonnegKernel V := s⁻¹ • K
  have hsi : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  have hK' : linftyNorm K' ≠ ⊤ := by
    rw [linftyNorm_smul_kernel]; exact ENNReal.mul_ne_top hsi hK
  have hpow : linftyNorm (K ^ (n + 1)) < s ^ (n + 1) := by
    have h1 := ENNReal.pow_lt_pow_left (Nat.succ_ne_zero n) hn
    rwa [one_div, ← Nat.cast_succ, ENNReal.rpow_inv_natCast_pow (Nat.succ_ne_zero n)] at h1
  have hρ' : linftySpectralRadius K' < 1 := by
    refine (linftySpectralRadius_lt_one_iff K').2 ⟨n, ?_⟩
    rw [smul_pow, linftyNorm_smul_kernel, ← ENNReal.inv_pow, mul_comm]
    calc linftyNorm (K ^ (n + 1)) * (s ^ (n + 1))⁻¹ < s ^ (n + 1) * (s ^ (n + 1))⁻¹ :=
          ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top hs))
            (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hs0)) hpow
      _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ hs0) (ENNReal.pow_ne_top hs)
  obtain ⟨C, hCt, hC⟩ := potential_le_mul_iSup hK' hρ'
  set y := G.discountedExpectedCharge G.unitCharge Q.rows s
  have hyle : ∀ R, y R ≤ C * s⁻¹ := fun R => by
    have hyR : y R = K'.potential (s⁻¹ • (1 : V → ℝ≥0∞)) R := by
      rw [← chargePerNode_unitCharge Q]; rfl
    rw [hyR]
    refine (hC _ R).trans ?_
    gcongr
    exact iSup_le fun _ => by simp
  have heq : G.chargePerNode G.unitCharge Q.rows + K • y = s • y :=
    (isLeast_discountedExpectedCharge _ _ hs0 hs).1
  have hyt : ∀ R, y R ≠ ⊤ := fun R => ne_top_of_le_ne_top (ENNReal.mul_ne_top hCt hsi) (hyle R)
  refine ⟨⟨hasChargeFloor_unitCharge, ⟨1, fun _ _ => le_rfl⟩, (C * s⁻¹).toNNReal, fun R => ?_⟩,
    fun R => pos_iff_ne_zero.mpr fun h0 => ?_, hyt, heq.le⟩
  · rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hCt hsi)]; exact hyle R
  · have h2 := congrFun heq R
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, chargePerNode_unitCharge,
      Pi.one_apply] at h2
    exact one_ne_zero (add_eq_zero.mp h2).1

/-- **Over the charges in `[γ_min, γ_max]` with bounded vectors the least share scale is the
bounded spectral radius** `ρ_∞` (`∞` where the mean matrix has unbounded row sums), for a law. -/
theorem leastShareScale_boundedChargeClass_eq_boundedSpectralRadius (Q : G.ProperLaw) :
    G.leastShareScale G.boundedChargeClass Q.rows = G.boundedSpectralRadius Q.rows := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_)
    (le_leastShareScale fun s hs0 hs _ _ hC hy =>
      (boundedSpectralRadius_lt_of_isDialVector Q hC hs0.ne' hs hy).le)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  obtain ⟨hC, hy⟩ := exists_boundedChargeClass_isDialVector Q hr hrt
  exact leastShareScale_le (pos_of_gt hr) hrt hC hy

/-- **Over the charges in `[γ_min, γ_max]` with bounded vectors the least share scale is never
attained**, for a law. -/
theorem not_isLeastShareScaleAttained_boundedChargeClass (Q : G.ProperLaw) :
    ¬ G.IsLeastShareScaleAttained G.boundedChargeClass Q.rows := by
  rintro ⟨hs0, hs, γ, y, hC, hy⟩
  have := boundedSpectralRadius_lt_of_isDialVector Q hC hs0.ne' hs hy
  rw [leastShareScale_boundedChargeClass_eq_boundedSpectralRadius] at this
  exact lt_irrefl _ this

/-! ### The path-divergent class, the chain of the classes, and the local criterion -/

/-- The unit charge is path-divergent. -/
theorem pathDivergentChargeClass_unitCharge (y : V → ℝ≥0∞) :
    G.pathDivergentChargeClass G.unitCharge y :=
  ⟨fun _ _ => one_pos, fun _ _ _ => by simp [unitCharge]⟩

/-- **The path-divergent least share scale is at most the global rate**: a law with finitely many
productions at every rule and an irreducible mean matrix (the unit charge is path-divergent and
realises every share scale above `ρ_glob`). -/
theorem leastShareScale_pathDivergentChargeClass_le_globalRate (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.leastShareScale G.pathDivergentChargeClass Q.rows ≤ G.globalRate Q.rows o := by
  refine le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  exact leastShareScale_le (pos_of_gt hr) hrt (pathDivergentChargeClass_unitCharge _)
    (exists_unitCharge_isDialVector hrow Q hK o hr hrt)

/-- **The inclusions of the classes order their least share scales**: `𝔰*_{≥0} ≤ 𝔰*_{>0} ≤ 𝔰*_fl
≤ 𝔰*_bd`, and `𝔰*_{>0} ≤ 𝔰*_{PD}`; any row function. -/
theorem leastShareScale_chain (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.leastShareScale G.nonnegFunClass Q ≤ G.leastShareScale G.positiveChargeClass Q ∧
      G.leastShareScale G.positiveChargeClass Q ≤ G.leastShareScale G.flooredChargeClass Q ∧
      G.leastShareScale G.flooredChargeClass Q ≤ G.leastShareScale G.boundedChargeClass Q ∧
      G.leastShareScale G.positiveChargeClass Q ≤ G.leastShareScale G.pathDivergentChargeClass Q :=
  ⟨leastShareScale_mono positiveChargeClass_le_nonnegFunClass Q,
    leastShareScale_mono flooredChargeClass_le_positiveChargeClass Q,
    leastShareScale_mono boundedChargeClass_le_flooredChargeClass Q,
    leastShareScale_mono pathDivergentChargeClass_le_positiveChargeClass Q⟩

/-- **`ρ_loc ≤ ρ_glob` as the inclusion of the feasible sets**: with finitely many productions at
every rule and an irreducible mean matrix, the local rate, which is `𝔰*_{≥0}`, is at most the global
rate, which is `𝔰*_fl`. -/
theorem localRate_le_globalRate_of_leastShareScale (hrow : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.localRate Q.rows o ≤ G.globalRate Q.rows o := by
  rw [← leastShareScale_nonnegFunClass_eq_localRate hK o,
    ← leastShareScale_flooredChargeClass_eq_globalRate hrow Q hK o]
  exact (leastShareScale_chain Q.rows).1.trans (leastShareScale_chain Q.rows).2.1

/-- **`ρ_glob ≤ ρ_∞` as the inclusion of the feasible sets**: a law with finitely many productions
at every rule and an irreducible mean matrix, the global rate being `𝔰*_fl` and the bounded spectral
radius `𝔰*_bd`. -/
theorem globalRate_le_boundedSpectralRadius_of_leastShareScale (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.globalRate Q.rows o ≤ G.boundedSpectralRadius Q.rows := by
  rw [← leastShareScale_flooredChargeClass_eq_globalRate hrow Q hK o,
    ← leastShareScale_boundedChargeClass_eq_boundedSpectralRadius Q]
  exact (leastShareScale_chain Q.rows).2.2.1

/-- **The local criterion at share scale one**: for an irreducible mean matrix (any row function),
`ρ_loc ≤ 1` iff some nonnegative function in place of the charge has a dial vector at share scale
one. -/
theorem localRate_le_one_iff_exists_isDialVector {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) (o : V) :
    G.localRate Q o ≤ 1 ↔ ∃ γ y, G.IsDialVector γ Q 1 y := by
  constructor
  · intro h
    obtain ⟨x, hx0, hxt, hx⟩ := (hK.exists_smul_le_self_iff o).2 h
    exact ⟨fun _ _ => 0, x, isDialVector_zeroFun_iff.mpr
      ⟨fun R => pos_iff_ne_zero.mpr (hx0 R), hxt, by rwa [one_smul]⟩⟩
  · rintro ⟨γ, y, hy⟩
    exact localRate_le_of_isDialVector hy o

/-- **The local criterion as a subinvariant vector**: for an irreducible mean matrix, `ρ_loc ≤ 1`
iff some finite positive `y` has `M_Q y ≤ y`. -/
theorem localRate_le_one_iff_exists_meanMatrix_smul_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) (o : V) :
    G.localRate Q o ≤ 1 ↔
      ∃ y : V → ℝ≥0∞, (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧ G.meanMatrix Q • y ≤ y := by
  rw [localRate_eq, ← hK.exists_smul_le_self_iff o]
  simp only [pos_iff_ne_zero]

/-- **The first-passage masses give the subinvariant vector**: for an irreducible mean matrix with
`ρ_loc ≤ 1`, the first-passage masses to `o` at `ρ_loc⁻¹` are finite, positive and subinvariant. -/
theorem meanMatrix_smul_firstPassageVector_le_self {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hK : (G.meanMatrix Q).IsIrreducible) {o : V} (h : G.localRate Q o ≤ 1) :
    (∀ R, 0 < firstPassageVector (G.meanMatrix Q) o (G.localRate Q o)⁻¹ R) ∧
      (∀ R, firstPassageVector (G.meanMatrix Q) o (G.localRate Q o)⁻¹ R ≠ ⊤) ∧
      G.meanMatrix Q • firstPassageVector (G.meanMatrix Q) o (G.localRate Q o)⁻¹ ≤
        firstPassageVector (G.meanMatrix Q) o (G.localRate Q o)⁻¹ := by
  have hρ : G.localRate Q o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  refine ⟨fun R => pos_iff_ne_zero.mpr (hK.firstPassageVector_ne_zero hρ R),
    hK.firstPassageVector_ne_top o, (hK.smul_firstPassageVector_le hρ).trans fun R => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left' h

end CountableSkeleton

end PricedGrammars

end
