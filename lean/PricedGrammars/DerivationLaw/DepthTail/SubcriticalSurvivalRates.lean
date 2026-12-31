/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.PowerAsymptotics
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar

/-!
# Exact survival rates of subcritical laws

The limit of the probability of a derivation of height above `n`, divided by `ρ ^ n`, at laws of
radius `ρ < 1`: along residue classes for an irreducible mean matrix, and along all `n` when the
powers of the mean matrix converge at rate `ρ`, in particular when one primitive class leads.

## Main results

* `tendsto_depthTail_div_pow_residue`: the depth tail along residue classes, on a grammar.
* `exists_pos_le_dotProduct_div_pow`: the survival constant is positive at every nonzero
  nonnegative left eigenvector.
* `tendsto_one_sub_iterate_div_pow_of_pow`: the survival constant without irreducibility.
* `tendsto_one_sub_iterate_div_pow_of_leading_class`: the survival constant at one leading
  primitive class.
* `tendsto_depthTail_div_pow_of_leading_class`: the depth tail at a reducible subcritical law with
  one leading class, on a grammar.

## Modeling decisions

* The depth tail of a rule is the mass of its derivations of height above `n`.

## Scope

* Laws of radius strictly between zero and one.

## Tags

subcritical branching, survival constant, depth tail
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix Filter MonotonePolySystem PricedGrammars
open scoped Topology

namespace PricedGrammars.Skeleton

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The depth tail along residue classes, on a grammar**: at a proper law with irreducible
`M_Q` of period `h` and `0 < ρ(M_Q) < 1`, with cyclic classes `c` and eigenvectors `u`, `v > 0`,
`u ⬝ v = 1`, there are `h` positive constants `κ j` with `Q_R(height > n) / ρ ^ n → κ j * v R`
along `c R + n = j`. -/
theorem tendsto_depthTail_div_pow_residue {G : PricedGrammars.Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {i₀ : V} {h : ℕ}
    (hper : (G.meanMatrix Q).IsPeriod i₀ h) {c : V → ZMod h}
    (hc : (G.meanMatrix Q).IsCyclicClassMap i₀ h c)
    (hρ0 : 0 < (G.meanMatrix Q).realRadius) (hρ1 : (G.meanMatrix Q).realRadius < 1)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u)
    (hvm : G.meanMatrix Q *ᵥ v = (G.meanMatrix Q).realRadius • v) (huv : u ⬝ᵥ v = 1) :
    let ρ := (G.meanMatrix Q).realRadius
    let surv : V → ℕ → ℝ := fun R n => (∑' τ : G.Derivation R,
      if n < PricedGrammars.DerivationLaw.height τ then
        PricedGrammars.DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ κ : ZMod h → ℝ, (∀ j, 0 < κ j) ∧ ∀ R j, Tendsto (fun n : ℕ => surv R n / ρ ^ n)
      (atTop ⊓ 𝓟 {n : ℕ | c R + n = j}) (𝓝 (κ j * v R)) := by
  intro ρ surv
  have hs : surv = fun R n => (1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0) R := by
    funext R n
    exact PricedGrammars.Skeleton.toReal_tsum_lt_height_rowsLaw hQ hρ1 n R
  rw [hs]
  exact tendsto_one_sub_iterate_div_pow_residue (F := G.offspringSystem Q hQ.1)
    (PricedGrammars.Skeleton.isProbabilistic_offspringSystem hQ) hM hper hc
        hu hv hum hvm huv hρ0 hρ1

end PricedGrammars.Skeleton

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- **The survival constant is positive at every nonzero nonnegative left eigenvector** of
eigenvalue `ρ` in `(0, 1)`, irreducible or not, for a probabilistic system: the infimum of
`u ⬝ (1 - F^n 0) / ρ ^ n` is positive. -/
theorem exists_pos_le_dotProduct_div_pow (hF : F.IsProbabilistic) {u : V → ℝ} {ρ : ℝ}
    (hu : ∀ R, 0 ≤ u R)
    (hu0 : u ≠ 0) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n := by
  classical
  set S : Set V := {R | 0 < u R} with hS
  set G := DepthTail.restrictSystem F S with hG
  have hGp : G.IsProbabilistic := DepthTail.restrictSystem_isProbabilistic F S hF
  obtain ⟨R₀, hR₀⟩ : ∃ R, u R ≠ 0 := Function.ne_iff.1 hu0
  have : Nonempty S := ⟨⟨R₀, lt_of_le_of_ne (hu R₀) (Ne.symm hR₀)⟩⟩
  have hoff : ∀ R, R ∉ S → u R = 0 := fun R h => le_antisymm (not_lt.1 h) (hu R)
  have split : ∀ g : V → ℝ, (∀ R, R ∉ S → g R = 0) → ∑ R, g R = ∑ R : S, g R := fun g hg => by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (by simp) g]
    exact (Finset.sum_filter_of_ne fun R _ h => by_contra fun h' => h (hg R h')).symm
  have hGu : (fun R : S => u R) ᵥ* G.meanMatrix = ρ • fun R : S => u R := by
    funext T
    have e := congrFun hum T
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [← e, split _ fun R h => by rw [hoff R h, zero_mul], hG, DepthTail.restrictSystem_meanMatrix]
    rfl
  have hle1 : ∀ n R, F.evalReal^[n] 0 R ≤ 1 := fun n R =>
    iterate_evalReal_le_one_of_le_one hF (fun _ => le_rfl) (fun _ => zero_le_one) n R
  have h0 : ∀ n R, 0 ≤ F.evalReal^[n] 0 R := fun n R => by
    induction n generalizing R with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact F.evalReal_nonneg ih R
  have hcmp : ∀ n (R : S), F.evalReal^[n] 0 R ≤ G.evalReal^[n] 0 R := fun n => by
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro R
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG,
        DepthTail.restrictSystem_evalReal]
      refine MonotonePolySystem.evalReal_le_evalReal (h0 n) (fun T => ?_) R
      by_cases hT : T ∈ S
      · exact (ih ⟨T, hT⟩).trans_eq (DepthTail.extendOne_mem S _ ⟨T, hT⟩).symm
      · rw [DepthTail.extendOne_notMem S _ hT]; exact hle1 n T
  have hpos := G.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hGp
    (fun R : S => R.2) hGu hρ hρ1
  refine hpos.trans_le (le_ciInf fun n => (ciInf_le ⟨0, ?_⟩ n).trans ?_)
  · rintro _ ⟨m, rfl⟩
    exact div_nonneg (G.dotProduct_one_sub_iterate_evalReal_nonneg hGp (fun R => R.2.le) m)
      (pow_nonneg hρ.le _)
  · refine div_le_div_of_nonneg_right ?_ (pow_nonneg hρ.le _)
    simp only [dotProduct]
    rw [split _ fun R h => by rw [hoff R h, zero_mul]]
    refine Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hu R)
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith [hcmp n R]

/-- **The survival constant without irreducibility.** If `M ^ k / ρ ^ k → v uᵀ` with `u ≥ 0` a left
eigenvector at `ρ` in `(0, 1)` and `u ⬝ v = 1`, the survival vector over `ρ ^ n` tends to `c v`,
where `c > 0` is the infimum of `u ⬝ (1 - F^n 0) / ρ ^ n`. Here the system is probabilistic and `M`
is its mean matrix. -/
theorem tendsto_one_sub_iterate_div_pow_of_pow (hF : F.IsProbabilistic) {u v : V → ℝ} {ρ : ℝ}
    (hu : ∀ R, 0 ≤ u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hconv : ∀ R S, Tendsto (fun k : ℕ => (F.meanMatrix ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S))) :
    0 < (⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) ∧
    ∀ R, Tendsto (fun n => (1 - F.evalReal^[n] 0) R / ρ ^ n) atTop
      (𝓝 ((⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) * v R)) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  refine ⟨exists_pos_le_dotProduct_div_pow hF hu hu0 hum hρ hρ1, fun R => ?_⟩
  set c := ⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n
  obtain ⟨C₀, hC⟩ : ∃ C₀, ∀ k R, ∑ S, (F.meanMatrix ^ k) R S ≤ C₀ * ρ ^ k := by
    have hb : ∀ R, ∃ B, ∀ k, ∑ S, (F.meanMatrix ^ k) R S / ρ ^ k ≤ B := fun R => by
      obtain ⟨B, hB⟩ := (tendsto_finsetSum _ fun S _ => hconv R S).bddAbove_range
      exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
    choose B hB using hb
    refine ⟨∑ R, |B R|, fun k R => ?_⟩
    rw [← div_le_iff₀ (pow_pos hρ k), Finset.sum_div]
    exact (hB R k).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun R => |B R|) (fun R _ => abs_nonneg _) (Finset.mem_univ R)))
  obtain ⟨C, hC0, happ⟩ := abs_one_sub_iterate_sub_pow_mulVec_le hF hρ hρ1 hC
  have hun := F.tendsto_dotProduct_one_sub_iterate_evalReal_div_pow hF hu hum hρ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : Tendsto (fun n : ℕ => C * ρ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul C
  have h2 : Tendsto (fun n => u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n * v R) atTop (𝓝 (c * v R)) :=
    hun.mul_const _
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
    (h2.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3)))).exists
  have h3 : Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ (1 - F.evalReal^[n] 0)) R / ρ ^ (n + k))
      atTop (𝓝 (u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n * v R)) := by
    have e := (tendsto_finsetSum Finset.univ fun S _ =>
      (hconv R S).mul_const ((1 - F.evalReal^[n] 0) S)).div_const (ρ ^ n)
    convert e using 1
    · funext k
      simp only [Matrix.mulVec, dotProduct, pow_add, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by field_simp
    · congr 1
      simp only [dotProduct, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => by ring
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h3 (ε / 3) (by positivity)
  refine ⟨n + K, fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  have hk := hK k (by omega)
  have ha := happ n k R
  have hp := pow_pos hρ (n + k)
  rw [← div_le_iff₀ hp] at ha
  nth_rewrite 1 [← abs_of_pos hp] at ha
  rw [← abs_div, sub_div] at ha
  rw [Real.dist_eq] at hk ⊢
  rw [Real.dist_eq] at hn2
  rw [abs_lt] at hk hn2 ⊢
  rw [abs_le] at ha
  constructor <;> linarith

end MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The survival constant at one leading primitive class** (reducible mean matrix): `C` has a
primitive block, no walk leaves `C` and returns, the block off `C` has radius below `ρ`, and `u`,
`v` are the eigenvectors at `ρ`. Then the survival vector over `ρ ^ n` tends to `c v` with `c > 0`.
Here the system is probabilistic, `0 < ρ < 1`, `u ≥ 0` is a left and `v` a right eigenvector of the
mean matrix with `u ⬝ v = 1`, `v > 0` on `C`, and `v = 0` at the rules outside `C` that `C` reaches.
-/
theorem tendsto_one_sub_iterate_div_pow_of_leading_class (hF : F.IsProbabilistic) {C : Set V}
    [Nonempty C] [Fintype C]
    {u v : V → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hprim : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPrimitive)
    (hcl : ∀ c ∈ C, ∀ i ∉ C, F.meanMatrix.Reachable c i → ∀ c' ∈ C, ¬ F.meanMatrix.Reachable i c')
    (hoff : (F.meanMatrix.blockOn Cᶜ).realRadius < ρ) (hu : ∀ i, 0 ≤ u i)
    (hvC : ∀ i ∈ C, 0 < v i) (hdn : ∀ c ∈ C, ∀ i ∉ C, F.meanMatrix.Reachable c i → v i = 0)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hvm : F.meanMatrix *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) :
    0 < (⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) ∧
    ∀ R, Tendsto (fun n => (1 - F.evalReal^[n] 0) R / ρ ^ n) atTop
      (𝓝 ((⨅ n, u ⬝ᵥ (1 - F.evalReal^[n] 0) / ρ ^ n) * v R)) :=
  tendsto_one_sub_iterate_div_pow_of_pow hF hu hum huv hρ hρ1
    (tendsto_pow_div_of_leading_class F.meanMatrix_nonneg hρ hprim hcl hoff hvC hdn hum hvm huv)

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The depth tail at a reducible subcritical law with one leading class, on a grammar**: at a
proper law with `0 < ρ(M_Q) < 1`, a class `C` of primitive block, no return to `C` from outside it,
radius below `ρ` off `C` and eigenvectors `u ≥ 0` (left) and `v` (right) at `ρ(M_Q)`, with
`u ⬝ v = 1`, `v > 0` on `C` and `v = 0` at the rules outside `C` that `C` reaches,
`Q_R(height > n) / ρ ^ n → c v R` at every rule, with `c > 0`. -/
theorem tendsto_depthTail_div_pow_of_leading_class {G : PricedGrammars.Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) {C : Set V} [Nonempty C] [Fintype C]
    (hρ0 : 0 < (G.meanMatrix Q).realRadius) (hρ1 : (G.meanMatrix Q).realRadius < 1)
    (hprim : ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPrimitive)
    (hcl : ∀ c ∈ C, ∀ i ∉ C, (G.meanMatrix Q).Reachable c i →
      ∀ c' ∈ C, ¬ (G.meanMatrix Q).Reachable i c')
    (hoff : ((G.meanMatrix Q).blockOn Cᶜ).realRadius < (G.meanMatrix Q).realRadius)
    {u v : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hvC : ∀ i ∈ C, 0 < v i)
    (hdn : ∀ c ∈ C, ∀ i ∉ C, (G.meanMatrix Q).Reachable c i → v i = 0)
    (hum : u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u)
    (hvm : G.meanMatrix Q *ᵥ v = (G.meanMatrix Q).realRadius • v) (huv : u ⬝ᵥ v = 1) :
    let ρ := (G.meanMatrix Q).realRadius
    let surv : V → ℕ → ℝ := fun R n => (∑' τ : G.Derivation R,
      if n < PricedGrammars.DerivationLaw.height τ then
        PricedGrammars.DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ c : ℝ, 0 < c ∧ ∀ R, Tendsto (fun n => surv R n / ρ ^ n) atTop (𝓝 (c * v R)) := by
  intro ρ surv
  have hs : surv = fun R n => (1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0) R := by
    funext R n
    exact PricedGrammars.Skeleton.toReal_tsum_lt_height_rowsLaw hQ hρ1 n R
  rw [hs]
  exact ⟨_, tendsto_one_sub_iterate_div_pow_of_leading_class (F := G.offspringSystem Q hQ.1)
    (PricedGrammars.Skeleton.isProbabilistic_offspringSystem hQ) hρ0 hρ1 hprim hcl hoff hu hvC hdn
    hum hvm huv⟩

end PricedGrammars.Skeleton
