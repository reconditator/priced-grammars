/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.SafeTiltWall
import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# A divergent normaliser at the radius: the linear component and its exitless wall point

Let `P` be a proper, strictly positive, subcritical table on an admissible grammar, with a finite
radius of convergence `x_P` of the size transform from the start. Suppose the transform diverges
at `x_P` at a rule `R₀` while it stays finite at every rule strictly below `R₀`. A branching cycle
in the component `C` of `R₀` would bound the transform there (`Z ≥ c·Z²`), so `C` is linear: on it
the transform solves a linear system whose input from below stays finite. Its block becomes
critical at `x_P`, the transforms on `C` diverge in its Perron direction, and the size-tilt rows at
the rules of `C` converge to an exitless table: zero at the exits of `C`, positive at its stays,
stochastic on `C`. The share vectors read off the tilts converge there to `n_R` times its rows.

## Main results

* `Skeleton.cutIf_linear_wall_limits` — on either arm: `C` is linear, the tilt rows on `C`
  converge to a proper table `L` vanishing exactly at the exits, positive at the stays and
  stochastic on `C`, and the share vectors converge to `n_R·L(p|R)` at the rules of `C`, which is
  the read-off of no strictly positive subcritical law.
* `Skeleton.isLinearComponent_of_sizeTransform_eq_top` — the component is linear.
* `Skeleton.exists_linear_wall_table` — the limit table and its properties.
* `Skeleton.tendsto_chartInv_of_stochastic_block` — along any approach by proper subcritical rows
  to a table whose block on `C` is irreducible and stochastic, the read-off share vectors converge
  to `n_T·L(p|T)·Σ_{S∈C} c_p(S)` at the rules of `C`.
* `Skeleton.tendsto_sizeTransform_nhdsLT_top`, `Skeleton.toReal_sizeTransform_eq_sum`,
  `Skeleton.exists_mul_toReal_sizeTransform_le_of_reach` — divergence from the left, the real root
  split, and reference bounds for the size transform.
* `Finset.prod_pow_eq_of_sum_le_one` — a product of powers of total exponent at most one is
  affine in the factors.

## Modeling decisions

* `x_P` is `G.sizeWall P s` read in `ℝ` (finite by hypothesis); "strictly below `R₀`" is
  `Condensation.StrictlyBelow`; linear, exit and stay are `Condensation.IsLinearComponent`,
  `Condensation.IsExit`, `Condensation.IsStay`.
* The size tilt is `Skeleton.sizeTiltRows`, read as the law it names; its share vector is
  `Skeleton.chartInv γ` of the skeleton chosen by the cut flag. Nothing here forms or edits a row.
* The limit table is defined on the rules of `C` (zero elsewhere); only its rows on `C` are read.

## Scope

* The convergence of the share vectors at a rule outside such a component that reaches one is not
  claimed; their limit points are closed share vectors
  (`Skeleton.cutIf_sizeTilt_wall_limit_points`).
* The law `P` of the wall results is strictly positive.
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace Finset

/-- A product of powers with total exponent at most one is affine in the factors:
`Π_{i∈s} f(i)^{c(i)} = 1 − Σ_{i∈s} c(i) + Σ_{i∈s} c(i)·f(i)` when `Σ_{i∈s} c(i) ≤ 1`. -/
theorem prod_pow_eq_of_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (c : ι → ℕ) (h : ∑ i ∈ s, c i ≤ 1) :
    ∏ i ∈ s, f i ^ c i = 1 - (∑ i ∈ s, c i : ℕ) + ∑ i ∈ s, (c i : ℝ) * f i := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · have hc : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff).1 h0
    rw [h0, Finset.prod_eq_one fun i hi => by rw [hc i hi, pow_zero],
      Finset.sum_eq_zero fun i hi => by rw [hc i hi, Nat.cast_zero, zero_mul]]
    simp
  · obtain ⟨j, hj, hcj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have hrest : ∑ i ∈ s.erase j, c i = 0 := by
      have := Finset.add_sum_erase s c hj
      omega
    have hcj1 : c j = 1 := by
      have := Finset.add_sum_erase s c hj
      omega
    have hc : ∀ i ∈ s, i ≠ j → c i = 0 := fun i hi hij =>
      (Finset.sum_eq_zero_iff).1 hrest i (Finset.mem_erase.2 ⟨hij, hi⟩)
    rw [h1, Finset.prod_eq_single j (fun i hi hij => by rw [hc i hi hij, pow_zero])
      (fun h => absurd hj h), Finset.sum_eq_single j
        (fun i hi hij => by rw [hc i hi hij, Nat.cast_zero, zero_mul]) (fun h => absurd hj h),
      hcj1]
    simp

end Finset

namespace PricedGrammars

namespace Skeleton

section Transform

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The size transform diverges from the left where it is infinite**: if `Z^{x₀}_S = ∞` then
`Z^x_S → ∞` as `x ↑ x₀`. -/
theorem tendsto_sizeTransform_nhdsLT_top {Q : G.ProdFun} {x₀ : ℝ} {S : V}
    (htop : BranchingGap.sizeTransform G Q x₀ S = ⊤) :
    Tendsto (fun x => BranchingGap.sizeTransform G Q x S) (𝓝[<] x₀) (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro B
  have hlt : (B : ℝ≥0∞) < ∑' τ : G.Derivation S,
      ENNReal.ofReal x₀ ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob Q) := by
    rw [← BranchingGap.sizeTransform, htop]; exact ENNReal.coe_lt_top
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨F, hF⟩ := hlt
  have hcont : Tendsto (fun x : ℝ => ∑ τ ∈ F,
      ENNReal.ofReal x ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob Q)) (𝓝[<] x₀)
      (𝓝 (∑ τ ∈ F, ENNReal.ofReal x₀ ^ DerivationLaw.nodeCount τ *
        ENNReal.ofReal (τ.prob Q))) := by
    refine tendsto_finsetSum _ fun τ _ => ?_
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (((ENNReal.continuous_pow _).comp ENNReal.continuous_ofReal).tendsto x₀).mono_left
      nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (lt_mem_nhds hF)] with x hx
  exact lt_of_lt_of_le hx (ENNReal.sum_le_tsum F)

/-- **The root split of the size transform in real numbers** at a rule where it is finite. Here the
rows `Q` are nonnegative and the parameter `x` is nonnegative. -/
theorem toReal_sizeTransform_eq_sum {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : ℝ} (hx : 0 ≤ x) {R : V}
    (hR : BranchingGap.sizeTransform G Q x R ≠ ⊤) :
    (BranchingGap.sizeTransform G Q x R).toReal = ∑ p : G.Production R,
      Q R p * x * ∏ S, (BranchingGap.sizeTransform G Q x S).toReal ^ G.mult R p S := by
  have hnode := BranchingGap.sizeTransform_node hQ x R
  have hterm : ∀ p ∈ (Finset.univ : Finset (G.Production R)),
      ENNReal.ofReal x * ENNReal.ofReal (Q R p) *
        ∏ S, BranchingGap.sizeTransform G Q x S ^ G.mult R p S ≠ ⊤ := fun p _ => by
    refine ne_top_of_le_ne_top hR ?_
    rw [hnode]
    exact Finset.single_le_sum (f := fun q => ENNReal.ofReal x * ENNReal.ofReal (Q R q)
      * ∏ S, BranchingGap.sizeTransform G Q x S ^ G.mult R q S) (fun q _ => zero_le)
      (Finset.mem_univ p)
  rw [hnode, ENNReal.toReal_sum hterm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_ofReal (hQ R p), ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_pow]
  ring

end Transform

section Linear

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **Reference bounds for the size transform.** At strictly positive rows, on an interval
`[x₀, x₁)` with `x₀ > 0` on which the transform is finite at every rule, and positive at `x₀` at
every rule, a rule `A` that reaches `B` has `κ·Z^x_B ≤ Z^x_A` for a constant `κ > 0` and every `x`
of the interval. -/
theorem exists_mul_toReal_sizeTransform_le_of_reach {P : G.ProdFun}
    (hP : G.IsPositiveLaw P) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀)
    (hfin : ∀ x ∈ Set.Ico x₀ x₁, ∀ S, BranchingGap.sizeTransform G P x S ≠ ⊤)
    (hpos : ∀ S, 0 < (BranchingGap.sizeTransform G P x₀ S).toReal) {A B : V}
    (h : Condensation.ReachByStep G A B) :
    ∃ κ > 0, ∀ x ∈ Set.Ico x₀ x₁, κ * (BranchingGap.sizeTransform G P x B).toReal ≤
      (BranchingGap.sizeTransform G P x A).toReal := by
  classical
  have hnn : ∀ R (p : G.Production R), 0 ≤ P R p := fun R p => (hP R p).le
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      ∀ x ∈ Set.Ico x₀ x₁, ∀ S, m ≤ (BranchingGap.sizeTransform G P x S).toReal := by
    refine ⟨min 1 (Finset.univ.inf' ⟨A, Finset.mem_univ A⟩ fun S =>
      (BranchingGap.sizeTransform G P x₀ S).toReal), lt_min one_pos ((Finset.lt_inf'_iff _).2
        fun S _ => hpos S), min_le_left _ _, fun x hx S => ?_⟩
    refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ S)).trans ?_)
    exact ENNReal.toReal_mono (hfin x hx S) (BranchingGap.sizeTransform_mono G P hx.1 S)
  have hedge : ∀ A B, Condensation.Refs G A B → ∃ κ > 0, ∀ x ∈ Set.Ico x₀ x₁,
      κ * (BranchingGap.sizeTransform G P x B).toReal ≤
        (BranchingGap.sizeTransform G P x A).toReal := by
    intro A B ⟨q, hq⟩
    set K := ∑ S, G.mult A q S with hK
    refine ⟨P A q * x₀ * m ^ K, mul_pos (mul_pos (hP A q) hx₀) (pow_pos hm0 K), fun x hx => ?_⟩
    set z : V → ℝ := fun S => (BranchingGap.sizeTransform G P x S).toReal with hz
    have hx0 : 0 ≤ x := hx₀.le.trans hx.1
    rw [toReal_sizeTransform_eq_sum hnn hx0 (hfin x hx A)]
    have hzm : ∀ S, m ≤ z S := hm x hx
    have hprod : z B * m ^ K ≤ ∏ S, z S ^ G.mult A q S := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ B), hK, ← Finset.add_sum_erase _ _
        (Finset.mem_univ B), pow_add]
      have h1 : z B * m ^ G.mult A q B ≤ z B ^ G.mult A q B := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq
        rw [hk, pow_succ, pow_succ]
        have hzB : 0 ≤ z B := hm0.le.trans (hzm B)
        calc z B * (m ^ k * m) ≤ z B * (z B ^ k * 1) := by
              gcongr
              exact hzm B
          _ = z B ^ k * z B := by ring
      have h2 : m ^ ∑ S ∈ Finset.univ.erase B, G.mult A q S ≤
          ∏ S ∈ Finset.univ.erase B, z S ^ G.mult A q S := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod (fun S _ => pow_nonneg hm0.le _)
          fun S _ => pow_le_pow_left₀ hm0.le (hzm S) _
      calc z B * (m ^ G.mult A q B * m ^ ∑ S ∈ Finset.univ.erase B, G.mult A q S)
          = (z B * m ^ G.mult A q B) * m ^ ∑ S ∈ Finset.univ.erase B, G.mult A q S := by ring
        _ ≤ z B ^ G.mult A q B * ∏ S ∈ Finset.univ.erase B, z S ^ G.mult A q S :=
            mul_le_mul h1 h2 (pow_nonneg hm0.le _) (pow_nonneg (hm0.le.trans (hzm B)) _)
    have hzB : 0 ≤ z B := hm0.le.trans (hzm B)
    have hzK : 0 ≤ z B * m ^ K := mul_nonneg hzB (pow_nonneg hm0.le K)
    calc P A q * x₀ * m ^ K * z B = P A q * x₀ * (z B * m ^ K) := by ring
      _ ≤ P A q * x * (z B * m ^ K) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx.1 (hP A q).le) hzK
      _ ≤ P A q * x * ∏ S, z S ^ G.mult A q S :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg (hP A q).le hx0)
      _ ≤ ∑ q', P A q' * x * ∏ S, z S ^ G.mult A q' S :=
          Finset.single_le_sum (f := fun q' => P A q' * x * ∏ S, z S ^ G.mult A q' S)
            (fun q' _ => mul_nonneg (mul_nonneg (hP A q').le hx0)
              (Finset.prod_nonneg fun S _ => pow_nonneg (hm0.le.trans (hzm S)) _))
            (Finset.mem_univ q)
  induction h with
  | single h => exact hedge _ _ h
  | @tail B' B _ h ih =>
    obtain ⟨κ₁, hκ₁, h₁⟩ := ih
    obtain ⟨κ₂, hκ₂, h₂⟩ := hedge B' B h
    refine ⟨κ₁ * κ₂, mul_pos hκ₁ hκ₂, fun x hx => ?_⟩
    calc κ₁ * κ₂ * (BranchingGap.sizeTransform G P x B).toReal
        = κ₁ * (κ₂ * (BranchingGap.sizeTransform G P x B).toReal) := by ring
      _ ≤ κ₁ * (BranchingGap.sizeTransform G P x B').toReal :=
          mul_le_mul_of_nonneg_left (h₂ x hx) hκ₁.le
      _ ≤ _ := h₁ x hx

/-- **The component where the transform first diverges is linear.** On a productive grammar,
preconditioned at `s`, let `P` be proper, strictly positive and subcritical with a
finite radius of convergence `x_P` from `s`. If `Z^{x_P}_{R₀} = ∞` while `Z^{x_P}_T < ∞` at every
rule strictly below `R₀`, the component of `R₀` is cyclic and every production of its rules keeps
at most one reference occurrence inside it: a branching cycle would bound the transform. -/
theorem isLinearComponent_of_sizeTransform_eq_top (hprod : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R₀ : V}
    (hR₀ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R₀ = ⊤)
    (hbelow : ∀ T, Condensation.StrictlyBelow G T R₀ →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤) :
    Condensation.IsLinearComponent G R₀ := by
  classical
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hnn : ∀ R (p : G.Production R), 0 ≤ P R p := fun R p => (hP.2.1 R p).le
  -- the component is cyclic
  have hcyc : ¬ Condensation.IsAcyclicComponent G R₀ := by
    intro hac
    refine (?_ : BranchingGap.sizeTransform G P xP R₀ ≠ ⊤) hR₀
    rw [BranchingGap.sizeTransform_node hnn]
    refine ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun S _ => ?_)
    by_cases hc : G.mult R₀ p S = 0
    · rw [hc, pow_zero]; exact ENNReal.one_ne_top
    · have hSR : S ≠ R₀ := fun h => hac.2 ⟨p, h ▸ hc⟩
      refine ENNReal.pow_ne_top (hbelow S ⟨Relation.TransGen.single ⟨p, hc⟩, ?_⟩)
      rw [hac.1, Finset.mem_singleton]
      exact hSR
  refine ⟨hcyc, fun S hS p => not_lt.1 fun h2 => ?_⟩
  set C := Condensation.component G R₀ with hCdef
  have hC : C ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents _ _).2 ⟨R₀, hcyc, rfl⟩
  have hR₀C : R₀ ∈ C := Condensation.mem_component_self G R₀
  have hcompS : Condensation.component G S = C :=
    CensusShape.component_eq_of_mem_cycComponents hC hS
  -- finiteness and positivity below the wall
  set x₀ := xP / 2 with hx₀def
  have hx₀ : 0 < x₀ := half_pos hxP
  have hfin : ∀ x ∈ Set.Ico x₀ xP, ∀ T, BranchingGap.sizeTransform G P x T ≠ ⊤ := fun x hx T =>
    sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw hprod hpre hP.2.1
      (hx₀.trans_le hx.1) (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2) T
  have hx₀I : x₀ ∈ Set.Ico x₀ xP := ⟨le_rfl, half_lt_self hxP⟩
  have hzpos : ∀ x ∈ Set.Ico x₀ xP, ∀ T, 0 < (BranchingGap.sizeTransform G P x T).toReal :=
    fun x hx T => ENNReal.toReal_pos
      (BranchingGap.sizeTransform_pos hprod hP.2.1 (hx₀.trans_le hx.1) T).ne' (hfin x hx T)
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      ∀ x ∈ Set.Ico x₀ xP, ∀ T, m ≤ (BranchingGap.sizeTransform G P x T).toReal := by
    refine ⟨min 1 (Finset.univ.inf' ⟨R₀, Finset.mem_univ R₀⟩ fun T =>
      (BranchingGap.sizeTransform G P x₀ T).toReal), lt_min one_pos ((Finset.lt_inf'_iff _).2
        fun T _ => hzpos x₀ hx₀I T), min_le_left _ _, fun x hx T => ?_⟩
    refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ T)).trans ?_)
    exact ENNReal.toReal_mono (hfin x hx T) (BranchingGap.sizeTransform_mono G P hx.1 T)
  -- every rule of `C` dominates `S` from below
  have hκ : ∀ T ∈ C, ∃ κ > 0, ∀ x ∈ Set.Ico x₀ xP, κ * (BranchingGap.sizeTransform G P x S).toReal
      ≤ (BranchingGap.sizeTransform G P x T).toReal := by
    intro T hT
    by_cases hTS : T = S
    · exact ⟨1, one_pos, fun x _ => by rw [one_mul, hTS]⟩
    · have hreach : Condensation.ReachByStep G T S := by
        rw [← hcompS, Condensation.mem_component_iff] at hT
        rcases hT with h | ⟨-, h⟩
        · exact absurd h hTS
        · exact h
      exact exists_mul_toReal_sizeTransform_le_of_reach hP.2.1 hx₀ hfin (hzpos x₀ hx₀I) hreach
  choose! κ hκpos hκle using hκ
  set κ' := min 1 (C.inf' ⟨R₀, hR₀C⟩ κ) with hκ'def
  have hκ'pos : 0 < κ' := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun T hT => hκpos T hT)
  have hκ'1 : κ' ≤ 1 := min_le_left _ _
  have hκ'le : ∀ T ∈ C, ∀ x ∈ Set.Ico x₀ xP, κ' * (BranchingGap.sizeTransform G P x S).toReal
      ≤ (BranchingGap.sizeTransform G P x T).toReal := fun T hT x hx =>
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (Finset.inf'_le _ hT))
      (hzpos x hx S).le).trans (hκle T hT x hx)
  -- the branching production bounds the transform at `S`
  set k₁ := ∑ T ∈ Finset.univ.filter (· ∉ C), G.mult S p T with hk₁
  set c₀ := P S p * x₀ * m ^ k₁ * κ' ^ 2 with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    exact mul_pos (mul_pos (mul_pos (hP.2.1 S p) hx₀) (pow_pos hm0 _)) (pow_pos hκ'pos 2)
  have hbound : ∀ x ∈ Set.Ico x₀ xP, (BranchingGap.sizeTransform G P x S).toReal ≤
      max (1 / κ') (1 / c₀) := by
    intro x hx
    set z : V → ℝ := fun T => (BranchingGap.sizeTransform G P x T).toReal with hz
    have hzS := hzpos x hx S
    by_cases hsmall : κ' * z S < 1
    · refine le_max_of_le_left ?_
      rw [le_div_iff₀ hκ'pos]
      linarith
    push Not at hsmall
    refine le_max_of_le_right ?_
    have hx0 : 0 ≤ x := hx₀.le.trans hx.1
    have hroot := toReal_sizeTransform_eq_sum hnn hx0 (hfin x hx S)
    have hprodge : (κ' * z S) ^ 2 * m ^ k₁ ≤ ∏ T, z T ^ G.mult S p T := by
      have hw : ∏ T, (if T ∈ C then κ' * z S else m) ^ G.mult S p T ≤
          ∏ T, z T ^ G.mult S p T := Finset.prod_le_prod
        (fun T _ => pow_nonneg (by split_ifs; exacts [(mul_pos hκ'pos hzS).le, hm0.le]) _)
        fun T _ => pow_le_pow_left₀ (by split_ifs; exacts [(mul_pos hκ'pos hzS).le, hm0.le])
          (by split_ifs with hTC; exacts [hκ'le T hTC x hx, hm x hx T]) _
      refine le_trans ?_ hw
      rw [show ∏ T, (if T ∈ C then κ' * z S else m) ^ G.mult S p T = ∏ T,
          (if T ∈ C then (κ' * z S) ^ G.mult S p T else m ^ G.mult S p T) from
        Finset.prod_congr rfl fun T _ => by split_ifs <;> rfl]
      rw [Finset.prod_ite, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hk₁]
      have hstay : 2 ≤ ∑ T ∈ Finset.univ.filter (· ∈ C), G.mult S p T := by
        have : Condensation.stayMult G S p = ∑ T ∈ Finset.univ.filter (· ∈ C), G.mult S p T := by
          rw [Condensation.stayMult, hcompS, Finset.filter_mem_eq_inter, Finset.univ_inter]
        omega
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsmall hstay) (pow_nonneg hm0.le _)
    have hroot' : z S = ∑ q, P S q * x * ∏ T, z T ^ G.mult S q T := hroot
    have hS : c₀ * z S ^ 2 ≤ z S := by
      calc c₀ * z S ^ 2 = P S p * x₀ * ((κ' * z S) ^ 2 * m ^ k₁) := by rw [hc₀]; ring
        _ ≤ P S p * x * ∏ T, z T ^ G.mult S p T := mul_le_mul
            (mul_le_mul_of_nonneg_left hx.1 (hP.2.1 S p).le) hprodge
            (mul_nonneg (pow_nonneg (mul_pos hκ'pos hzS).le _) (pow_nonneg hm0.le _))
            (mul_nonneg (hP.2.1 S p).le hx0)
        _ ≤ ∑ q, P S q * x * ∏ T, z T ^ G.mult S q T :=
            Finset.single_le_sum (f := fun q => P S q * x * ∏ T, z T ^ G.mult S q T)
              (fun q _ => mul_nonneg (mul_nonneg (hP.2.1 S q).le hx0)
                (Finset.prod_nonneg fun T _ => pow_nonneg (hzpos x hx T).le _))
              (Finset.mem_univ p)
        _ = z S := hroot'.symm
    rw [le_div_iff₀ hc₀pos]
    nlinarith
  -- but the transform at `R₀` diverges
  obtain ⟨κ₀, hκ₀, hκ₀le⟩ : ∃ κ₀ > 0, ∀ x ∈ Set.Ico x₀ xP,
      κ₀ * (BranchingGap.sizeTransform G P x R₀).toReal ≤
        (BranchingGap.sizeTransform G P x S).toReal := by
    by_cases hSR : S = R₀
    · exact ⟨1, one_pos, fun x _ => by rw [one_mul, hSR]⟩
    · have hreach : Condensation.ReachByStep G S R₀ := by
        rw [hCdef, Condensation.mem_component_iff] at hS
        rcases hS with h | ⟨-, h⟩
        · exact absurd h hSR
        · exact h
      exact exists_mul_toReal_sizeTransform_le_of_reach hP.2.1 hx₀ hfin (hzpos x₀ hx₀I) hreach
  have hdiv := tendsto_sizeTransform_nhdsLT_top hR₀
  have hev := (hdiv.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top
    (r := max (1 / κ') (1 / c₀) / κ₀)))).and (Ico_mem_nhdsLT (half_lt_self hxP))
  obtain ⟨x, hx1, hx2⟩ := hev.exists
  have hle : (BranchingGap.sizeTransform G P x R₀).toReal ≤ max (1 / κ') (1 / c₀) / κ₀ := by
    rw [le_div_iff₀ hκ₀, mul_comm]
    exact (hκ₀le x hx2).trans (hbound x hx2)
  rw [← ENNReal.ofReal_toReal (hfin x hx2 R₀)] at hx1
  exact absurd (ENNReal.ofReal_le_ofReal hle) (not_le.2 hx1)

/-- **Read-off shares at a stochastic block**, along any approach by proper subcritical rows. On
a skeleton, at a positive charge, let `L` be proper on the rules of a set `C`, with
the block of `M_L` on `C` irreducible and stochastic (`Σ_{S∈C} M_L(T,S) = 1` on `C`), and let rows
`P_t`, eventually proper and subcritical, converge to `L` on the rules of `C`. Then at every rule
`T` of `C` the read-off share vectors converge to `n_T·L(p|T)·Σ_{S∈C} c_p(S)`: the expected
charges on `C` diverge with a flat direction and swamp everything below. -/
theorem tendsto_chartInv_of_stochastic_block {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {L : G.ProdFun} {C : Finset V} (hCne : C.Nonempty)
    (hL : ∀ T ∈ C, (∀ p : G.Production T, 0 ≤ L T p) ∧ ∑ p : G.Production T, L T p = 1)
    (hirr : ((G.meanMatrix L).submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))).IsIrreducible)
    (hstoch : ∀ T ∈ C, ∑ S ∈ C, G.meanMatrix L T S = 1) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (L T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {R : V} (hR : R ∈ C)
    (p : G.Production R) :
    Tendsto (fun t => G.chartInv γ (P t) R p) l
      (𝓝 (G.n R * L R p * ∑ S ∈ C, (G.mult R p S : ℝ))) := by
  classical
  have hCn : Nonempty {x // x ∈ C} := ⟨⟨R, hR⟩⟩
  have hsumC : ∀ f : V → ℝ, ∑ b : {x // x ∈ C}, f b = ∑ S ∈ C, f S := fun f =>
    Finset.sum_coe_sort C f
  set M := G.meanMatrix L with hMdef
  have hv1 : ∀ a : {x // x ∈ C}, ((M.submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))) *ᵥ fun _ => (1 : ℝ)) a = 1 * (fun _ => (1 : ℝ)) a :=
    fun a => by
      change ∑ b : {x // x ∈ C}, M a b * 1 = 1 * 1
      rw [hsumC (fun S => M a S * 1)]
      simp only [mul_one]
      exact hstoch a a.2
  obtain ⟨lv, hlv, hlvM⟩ := Matrix.exists_left_pos_eigenvector hirr (fun _ => one_pos) hv1
  set u : V → ℝ := fun T => if h : T ∈ C then lv ⟨T, h⟩ else 0 with hudef
  have hu : ∀ T ∈ C, 0 < u T := fun T hT => by simp only [hudef, dif_pos hT]; exact hlv _
  have huM1 : ∀ S ∈ C, ∑ T ∈ C, u T * M T S = u S := fun S hS => by
    have h := hlvM ⟨S, hS⟩
    rw [one_mul] at h
    change ∑ a : {x // x ∈ C}, lv a * M a S = lv ⟨S, hS⟩ at h
    rw [← hsumC (fun T => u T * M T S)]
    simp only [hudef, dif_pos hS]
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by simp only [dif_pos a.2]
  -- the rows and the charges converge on `C`
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  set N : ι → ℝ := fun t => ∑ S ∈ C, Γ t S
  set g : ι → V → ℝ := fun t S => Γ t S / N t with hgdef
  have hMt : ∀ T ∈ C, ∀ S, Tendsto (fun t => G.meanMatrix (P t) T S) l (𝓝 (M T S)) :=
    fun T hT S => by
      simp only [hMdef, meanMatrix_apply]
      exact tendsto_finsetSum _ fun q _ => (hP T hT q).mul_const _
  have hdQ : ∀ T ∈ C, 0 < G.chargePerNode γ L T := fun T hT => by
    rw [chargePerNode_apply]
    obtain ⟨q, hq⟩ : ∃ q : G.Production T, 0 < L T q := by
      by_contra hall
      push Not at hall
      have h1 := (hL T hT).2
      have : ∑ q : G.Production T, L T q ≤ 0 := Finset.sum_nonpos fun q _ => hall q
      linarith
    exact lt_of_lt_of_le (mul_pos hq (hγ T q)) (Finset.single_le_sum (f := fun q =>
      L T q * γ T q) (fun q _ => mul_nonneg ((hL T hT).1 q) (hγ T q).le) (Finset.mem_univ q))
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hfix : ∀ᶠ t in l, ∀ T, Γ t T = G.chargePerNode γ (P t) T +
      ∑ S, G.meanMatrix (P t) T S * Γ t S := hsafe.mono fun t ht T => by
    have := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2 γ) T
    rw [Pi.add_apply] at this
    exact this
  have hdnn : ∀ᶠ t in l, ∀ T, 0 ≤ G.chargePerNode γ (P t) T := hsafe.mono fun t ht T => by
    rw [chargePerNode_apply]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (ht.1.1 T q) (hγ T q).le
  have hNpos : ∀ᶠ t in l, 0 < N t := by
    filter_upwards [hΓpos] with t ht
    exact Finset.sum_pos (fun S _ => ht S) ⟨R, hR⟩
  -- the divergence of the charges on `C`
  have hNtop : Tendsto N l atTop := tendsto_sum_expectedCharge_atTop_of_left_fixed
    (fun T p => (hγ T p).le) (fun T hT => (hu T hT).le) huM1
    (Finset.sum_pos (fun T hT => mul_pos (hu T hT) (hdQ T hT)) hCne) hP
    (hsafe.mono fun t ht => ⟨ht.1.1, ht.2⟩)
  -- the flat direction on `C`
  have hcard : (0 : ℝ) < C.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨R, hR⟩)
  have hdir : ∀ S ∈ C, Tendsto (fun t => g t S) l (𝓝 (1 / C.card)) := fun S hS => by
    have hv : ∀ T ∈ C, ∑ S' ∈ C, G.meanMatrix L T S' * 1 = 1 := fun T hT => by
      simp only [mul_one]; exact hstoch T hT
    have h := tendsto_expectedCharge_div_sum_of_right_fixed (v := fun _ => (1 : ℝ)) hγ hirr
      (fun _ _ => one_pos) hv hP hsafe hS
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
  -- the charges below `C` are swamped
  have hexcess : ∀ T ∈ C, Tendsto (fun t => G.chargePerNode γ (P t) T / N t +
      ∑ S ∈ Cᶜ, G.meanMatrix (P t) T S * g t S) l (𝓝 0) := by
    intro T hT
    have heq : ∀ᶠ t in l, G.chargePerNode γ (P t) T / N t +
        ∑ S ∈ Cᶜ, G.meanMatrix (P t) T S * g t S =
        g t T - ∑ S ∈ C, G.meanMatrix (P t) T S * g t S := by
      filter_upwards [hfix, hNpos] with t h1 h2
      have hsplit : ∑ S, G.meanMatrix (P t) T S * Γ t S =
          ∑ S ∈ C, G.meanMatrix (P t) T S * Γ t S + ∑ S ∈ Cᶜ, G.meanMatrix (P t) T S * Γ t S :=
        (Finset.sum_add_sum_compl C _).symm
      simp only [hgdef]
      rw [h1 T, hsplit, add_div, add_div, Finset.sum_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring
    have hlim : Tendsto (fun t => g t T - ∑ S ∈ C, G.meanMatrix (P t) T S * g t S) l
        (𝓝 (1 / C.card - ∑ S ∈ C, M T S * (1 / C.card))) :=
      (hdir T hT).sub (tendsto_finsetSum _ fun S hS => (hMt T hT S).mul (hdir S hS))
    rw [← Finset.sum_mul, hstoch T hT, one_mul, sub_self] at hlim
    exact hlim.congr' (heq.mono fun t h => h.symm)
  have hout : Tendsto (fun t => P t R p * ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * g t S) l (𝓝 0) := by
    have hlo : ∀ᶠ t in l, 0 ≤ P t R p * ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * g t S := by
      filter_upwards [hsafe, hΓpos, hNpos] with t h1 h2 h3
      exact mul_nonneg (h1.1.1 R p) (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h2 S).le h3.le))
    have hup : ∀ᶠ t in l, P t R p * ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * g t S ≤
        G.chargePerNode γ (P t) R / N t + ∑ S ∈ Cᶜ, G.meanMatrix (P t) R S * g t S := by
      filter_upwards [hsafe, hΓpos, hNpos, hdnn] with t h1 h2 h3 h4
      have hd : 0 ≤ G.chargePerNode γ (P t) R / N t := div_nonneg (h4 R) h3.le
      refine le_add_of_nonneg_of_le hd ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [meanMatrix_apply, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (h2 S).le h3.le)
      exact Finset.single_le_sum (f := fun q => P t R q * (G.mult R q S : ℝ))
        (fun q _ => mul_nonneg (h1.1.1 R q) (Nat.cast_nonneg _)) (Finset.mem_univ p)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexcess R hR) hlo hup
  -- the share limit
  have hin : Tendsto (fun t => P t R p * ∑ S ∈ C, (G.mult R p S : ℝ) * g t S) l
      (𝓝 (L R p * ∑ S ∈ C, (G.mult R p S : ℝ) * (1 / C.card))) :=
    (hP R hR p).mul (tendsto_finsetSum _ fun S hS => (hdir S hS).const_mul _)
  have hγN : Tendsto (fun t => P t R p * (γ R p / N t)) l (𝓝 (L R p * 0)) :=
    (hP R hR p).mul (tendsto_const_nhds.div_atTop hNtop)
  have hnum := ((hγN.add hin).add hout).const_mul (G.n R : ℝ)
  have hlim := hnum.div (hdir R hR) (one_div_pos.2 hcard).ne'
  have heq : ∀ᶠ t in l, (G.n R : ℝ) * (P t R p * (γ R p / N t) +
      P t R p * ∑ S ∈ C, (G.mult R p S : ℝ) * g t S +
      P t R p * ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * g t S) / g t R = G.chartInv γ (P t) R p := by
    filter_upwards [hΓpos, hNpos] with t h1 h2
    rw [chartInv_apply, prodChargeAtExpected_apply]
    have hs : ∑ S, (G.mult R p S : ℝ) * Γ t S = N t * (∑ S ∈ C, (G.mult R p S : ℝ) * g t S +
        ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * g t S) := by
      rw [Finset.sum_add_sum_compl C (fun S => (G.mult R p S : ℝ) * g t S), Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by simp only [hgdef]; field_simp
    rw [hs]
    have hΓR := (h1 R).ne'
    have hN := h2.ne'
    simp only [hgdef, hΓdef] at hΓR ⊢
    field_simp
    ring
  refine (hlim.congr' heq).trans (le_of_eq ?_)
  congr 1
  rw [← Finset.sum_mul]
  field_simp
  ring

/-- **The table of the stays along a fixed vector is stochastic on its component.** Let `C` be a
set of rules, each with component `C`, whose productions reference `C` at most once, `a` numbers
positive on the productions of `C`, and `v` positive on `C` with
`Σ_p a_p·Σ_{S ∈ C} c_p(S)·v_S = v_T` at every `T ∈ C`. Let `L` be a table with
`L(p|T) = a_p·(Σ_{S ∈ C} c_p(S)·v_S)/v_T` on `C`. Then on `C` the rows of `L` sum to one, `L`
vanishes exactly at the exits, is positive at the stays, and `Σ_{S ∈ C} M_L(T, S) = 1`. -/
private theorem sum_eq_one_and_eq_zero_iff_isExit_of_eq_mul_div {C : Finset V}
    (hcomp : ∀ T ∈ C, Condensation.component G T = C)
    (hk : ∀ T ∈ C, ∀ p : G.Production T, ∑ S ∈ C, G.mult T p S ≤ 1) {a L : G.ProdFun}
    (ha : ∀ T ∈ C, ∀ p : G.Production T, 0 < a T p) {v : V → ℝ} (hv : ∀ S ∈ C, 0 < v S)
    (hav : ∀ T ∈ C, ∑ p : G.Production T, a T p * ∑ S ∈ C, (G.mult T p S : ℝ) * v S = v T)
    (hL : ∀ T ∈ C, ∀ p : G.Production T,
      L T p = a T p * (∑ S ∈ C, (G.mult T p S : ℝ) * v S) / v T) :
    (∀ R ∈ C, ∑ p : G.Production R, L R p = 1) ∧
    (∀ R ∈ C, ∀ p : G.Production R, (L R p = 0 ↔ Condensation.IsExit G R p)) ∧
    (∀ R ∈ C, ∀ p : G.Production R, Condensation.IsStay G R p → 0 < L R p) ∧
    ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix L R S = 1 := by
  have hexit : ∀ T ∈ C, ∀ p : G.Production T,
      (∑ S ∈ C, (G.mult T p S : ℝ) * v S = 0 ↔ Condensation.IsExit G T p) := by
    intro T hT p
    rw [Finset.sum_eq_zero_iff_of_nonneg fun S hS =>
      mul_nonneg (Nat.cast_nonneg _) (hv S hS).le]
    simp only [Condensation.IsExit, Condensation.IsStay, hcomp T hT, not_exists, not_and,
      not_not]
    refine forall₂_congr fun S hS => ?_
    rw [mul_eq_zero, or_iff_left (hv S hS).ne', Nat.cast_eq_zero]
  refine ⟨fun T hT => ?_, fun T hT p => ?_, fun T hT p hstay => ?_, fun T hT => ?_⟩
  · -- the rows of the table sum to one
    simp only [hL T hT]
    rw [← Finset.sum_div, hav T hT, div_self (hv T hT).ne']
  · -- the table vanishes exactly at the exits
    rw [hL T hT p, div_eq_zero_iff, or_iff_left (hv T hT).ne', mul_eq_zero,
      or_iff_right (ha T hT p).ne', hexit T hT p]
  · -- the table is positive at the stays
    rw [hL T hT p]
    refine div_pos (mul_pos (ha T hT p) (lt_of_le_of_ne (Finset.sum_nonneg fun S hS =>
      mul_nonneg (Nat.cast_nonneg _) (hv S hS).le) fun h => ?_)) (hv T hT)
    exact ((hexit T hT p).1 h.symm) hstay
  · -- the table is stochastic on `C`
    have hLk : ∀ p : G.Production T, L T p * (∑ S ∈ C, G.mult T p S : ℕ) = L T p := fun p => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk T hT p) with h0 | h1
      · have hex : Condensation.IsExit G T p := by
          rw [← hexit T hT p]
          exact Finset.sum_eq_zero fun S hS => by
            rw [(Finset.sum_eq_zero_iff).1 h0 S hS, Nat.cast_zero, zero_mul]
        have : L T p = 0 := by
          rw [hL T hT p, div_eq_zero_iff]
          exact Or.inl (mul_eq_zero.2 (Or.inr ((hexit T hT p).2 hex)))
        rw [this, zero_mul]
      · rw [h1, Nat.cast_one, mul_one]
    calc ∑ S ∈ C, G.meanMatrix L T S
        = ∑ p : G.Production T, L T p * (∑ S ∈ C, G.mult T p S : ℕ) := by
          simp only [meanMatrix_apply, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_comm
      _ = 1 := by
          rw [Finset.sum_congr rfl fun p _ => hLk p]
          simp only [hL T hT]
          rw [← Finset.sum_div, hav T hT, div_self (hv T hT).ne']

/-- **The limit table on the linear component where the transform first diverges.** On a productive
grammar, preconditioned at `s`, let `P` be proper, strictly positive and subcritical with a finite
radius of convergence `x_P` from `s`, and let `Z^{x_P}_{R₀} = ∞` while `Z^{x_P}_T < ∞` at every rule
strictly below `R₀`. Then as `x ↑ x_P` the size-tilt rows at the rules of the component `C` of `R₀`
converge to a proper table `L` that vanishes exactly at the exits of `C`, is positive at its stays,
and is stochastic on `C`. -/
theorem exists_linear_wall_table (hprod : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R₀ : V}
    (hR₀ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R₀ = ⊤)
    (hbelow : ∀ T, Condensation.StrictlyBelow G T R₀ →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤) :
    ∃ L : G.ProdFun,
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Tendsto (fun x => G.sizeTiltRows P x R p) (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 (L R p))) ∧
      (∀ R ∈ Condensation.component G R₀, ∑ p : G.Production R, L R p = 1) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        (L R p = 0 ↔ Condensation.IsExit G R p)) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Condensation.IsStay G R p → 0 < L R p) ∧
      ∀ R ∈ Condensation.component G R₀,
        ∑ S ∈ Condensation.component G R₀, G.meanMatrix L R S = 1 := by
  classical
  have hlin := isLinearComponent_of_sizeTransform_eq_top hprod hpre hP hinf hR₀ hbelow
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hnn : ∀ R (p : G.Production R), 0 ≤ P R p := fun R p => (hP.2.1 R p).le
  set C := Condensation.component G R₀ with hCdef
  have hC : C ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents _ _).2 ⟨R₀, hlin.1, rfl⟩
  have hR₀C : R₀ ∈ C := Condensation.mem_component_self G R₀
  have hcompC : ∀ T ∈ C, Condensation.component G T = C := fun T hT =>
    CensusShape.component_eq_of_mem_cycComponents hC hT
  have hk : ∀ T ∈ C, ∀ p : G.Production T, ∑ S ∈ C, G.mult T p S ≤ 1 := fun T hT p => by
    have := hlin.2 T hT p
    rwa [Condensation.stayMult, hcompC T hT] at this
  -- finiteness and positivity below the wall
  set x₀ := xP / 2 with hx₀def
  have hx₀ : 0 < x₀ := half_pos hxP
  have hfin : ∀ x ∈ Set.Ico x₀ xP, ∀ T, BranchingGap.sizeTransform G P x T ≠ ⊤ := fun x hx T =>
    sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw hprod hpre hP.2.1
      (hx₀.trans_le hx.1) (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2) T
  have hzpos : ∀ x ∈ Set.Ico x₀ xP, ∀ T, 0 < (BranchingGap.sizeTransform G P x T).toReal :=
    fun x hx T => ENNReal.toReal_pos
      (BranchingGap.sizeTransform_pos hprod hP.2.1 (hx₀.trans_le hx.1) T).ne' (hfin x hx T)
  have hIco : Set.Ico x₀ xP ∈ 𝓝[<] xP := Ico_mem_nhdsLT (half_lt_self hxP)
  -- the rules referenced from `C` outside `C` are strictly below `R₀`
  have hout : ∀ T ∈ C, ∀ p : G.Production T, ∀ S ∉ C, G.mult T p S ≠ 0 →
      BranchingGap.sizeTransform G P xP S ≠ ⊤ := by
    intro T hT p S hS hm
    refine hbelow S ⟨?_, hS⟩
    rw [hCdef, Condensation.mem_component_iff] at hT
    rcases hT with rfl | ⟨h, -⟩
    · exact Relation.TransGen.single ⟨p, hm⟩
    · exact h.tail ⟨p, hm⟩
  set z : ℝ → V → ℝ := fun x T => (BranchingGap.sizeTransform G P x T).toReal with hzdef
  set a : ℝ → (T : V) → G.Production T → ℝ := fun x T p =>
    P T p * x * ∏ S ∈ Finset.univ.filter (· ∉ C), z x S ^ G.mult T p S with hadef
  have ha : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun x => a x T p) (𝓝[<] xP) (𝓝 (a xP T p)) :=
    fun T hT p => by
      have hx : Tendsto (fun x : ℝ => x) (𝓝[<] xP) (𝓝 xP) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
      refine (tendsto_const_nhds.mul hx).mul (tendsto_finsetProd _ fun S hS => ?_)
      by_cases hm : G.mult T p S = 0
      · simp only [hm, pow_zero]; exact tendsto_const_nhds
      · exact (tendsto_toReal_sizeTransform_nhdsLT hnn hxP
          (hout T hT p S (Finset.mem_filter.1 hS).2 hm)).pow _
  have hapos : ∀ T ∈ C, ∀ p : G.Production T, 0 < a xP T p := fun T hT p => by
    refine mul_pos (mul_pos (hP.2.1 T p) hxP) (Finset.prod_pos fun S hS => ?_)
    by_cases hm : G.mult T p S = 0
    · simp [hm]
    · exact pow_pos (ENNReal.toReal_pos (BranchingGap.sizeTransform_pos hprod hP.2.1 hxP S).ne'
        (hout T hT p S (Finset.mem_filter.1 hS).2 hm)) _
  -- the tilt rows and the root split, through the linear structure
  have hsplit : ∀ x, ∀ T ∈ C, ∀ p : G.Production T, P T p * x * ∏ S, z x S ^ G.mult T p S =
      a x T p * (1 - (∑ S ∈ C, G.mult T p S : ℕ) + ∑ S ∈ C, (G.mult T p S : ℝ) * z x S) := by
    intro x T hT p
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ C),
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_pow_eq_of_sum_le_one C (z x) (G.mult T p) (hk T hT p), hadef]
    ring
  have hrow : ∀ x, ∀ T ∈ C, ∀ p : G.Production T, G.sizeTiltRows P x T p =
      a x T p * (1 - (∑ S ∈ C, G.mult T p S : ℕ) + ∑ S ∈ C, (G.mult T p S : ℝ) * z x S) /
        z x T := fun x T hT p => by
    rw [sizeTiltRows_apply, hsplit x T hT p]
  have hroot : ∀ x ∈ Set.Ico x₀ xP, ∀ T ∈ C, z x T = ∑ p : G.Production T,
      a x T p * (1 - (∑ S ∈ C, G.mult T p S : ℕ) + ∑ S ∈ C, (G.mult T p S : ℝ) * z x S) :=
    fun x hx T hT => by
      rw [hzdef]
      simp only
      rw [toReal_sizeTransform_eq_sum hnn (hx₀.le.trans hx.1) (hfin x hx T)]
      exact Finset.sum_congr rfl fun p _ => hsplit x T hT p
  -- the linear system on `C`
  have hCne : Nonempty {x // x ∈ C} := ⟨⟨R₀, hR₀C⟩⟩
  have hsumC : ∀ f : V → ℝ, ∑ b : {x // x ∈ C}, f b = ∑ S ∈ C, f S := fun f =>
    Finset.sum_coe_sort C f
  set A : ℝ → Matrix {x // x ∈ C} {x // x ∈ C} ℝ := fun x i j =>
    ∑ p : G.Production i, a x i p * (G.mult i p j : ℝ) with hAdef
  set b : ℝ → {x // x ∈ C} → ℝ := fun x i =>
    ∑ p : G.Production i, a x i p * (1 - (∑ S ∈ C, G.mult i p S : ℕ)) with hbdef
  set y : ℝ → {x // x ∈ C} → ℝ := fun x i => z x i with hydef
  have ha0 : ∀ x ∈ Set.Ico x₀ xP, ∀ T (p : G.Production T), 0 ≤ a x T p := fun x hx T p =>
    mul_nonneg (mul_nonneg (hnn T p) (hx₀.le.trans hx.1))
      (Finset.prod_nonneg fun S _ => pow_nonneg (hzpos x hx S).le _)
  have hk1 : ∀ i : {x // x ∈ C}, ∀ p : G.Production i,
      (0 : ℝ) ≤ 1 - (∑ S ∈ C, G.mult i p S : ℕ) := fun i p => by
    have := hk i i.2 p
    have : ((∑ S ∈ C, G.mult i p S : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have hfixy : ∀ x ∈ Set.Ico x₀ xP, ∀ i, y x i = b x i + (A x *ᵥ y x) i := fun x hx i => by
    have h := hroot x hx i i.2
    have hAy : (A x *ᵥ y x) i = ∑ p : G.Production i, a x i p *
        ∑ S ∈ C, (G.mult i p S : ℝ) * z x S := by
      change ∑ j : {x // x ∈ C}, (∑ p : G.Production i, a x i p * (G.mult i p j : ℝ)) *
        z x j = _
      rw [hsumC (fun S => (∑ p : G.Production i, a x i p * (G.mult i p S : ℝ)) * z x S)]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hAy, hbdef, hydef]
    simp only
    rw [h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hAnn : ∀ x ∈ Set.Ico x₀ xP, ∀ i j, 0 ≤ A x i j := fun x hx i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg (ha0 x hx i p) (Nat.cast_nonneg _)
  have hbnn : ∀ x ∈ Set.Ico x₀ xP, ∀ i, 0 ≤ b x i := fun x hx i =>
    Finset.sum_nonneg fun p _ => mul_nonneg (ha0 x hx i p) (hk1 i p)
  have hAlim : Tendsto A (𝓝[<] xP) (𝓝 (A xP)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tendsto_finsetSum _ fun p _ => (ha i i.2 p).mul_const _
  have hblim : Tendsto b (𝓝[<] xP) (𝓝 (b xP)) :=
    tendsto_pi_nhds.2 fun i => tendsto_finsetSum _ fun p _ => (ha i i.2 p).mul_const _
  -- the limit block is irreducible
  have hirr : (A xP).IsIrreducible := by
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ T ∈ C, ∀ p : G.Production T, δ ≤ a xP T p := by
      refine ⟨C.inf' ⟨R₀, hR₀C⟩ fun T => Finset.univ.inf'
          (Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (G.n_pos T)))
          fun p => a xP T p, (Finset.lt_inf'_iff _).2 fun T hT =>
            (Finset.lt_inf'_iff _).2 fun p _ => hapos T hT p, fun T hT p => ?_⟩
      exact (Finset.inf'_le _ hT).trans (Finset.inf'_le _ (Finset.mem_univ p))
    have hW : G.IsPositiveLaw (fun _ _ => δ) := fun _ _ => hδ
    refine Matrix.isIrreducible_of_le (isIrreducible_submatrix_meanMatrix hW hC) fun i j => ?_
    change G.meanMatrix (fun _ _ => δ) i j ≤ ∑ p : G.Production i, a xP i p * (G.mult i p j : ℝ)
    rw [meanMatrix_apply]
    exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hδle i i.2 p) (Nat.cast_nonneg _)
  obtain ⟨v, r, hv, hr, hAv, -⟩ := Matrix.exists_perron hirr
  obtain ⟨lv, hlv, hlA⟩ := Matrix.exists_left_pos_eigenvector hirr hv hAv
  -- the transform at `R₀` diverges
  have hR₀top : Tendsto (fun x => z x R₀) (𝓝[<] xP) atTop := by
    rw [← ENNReal.tendsto_ofReal_nhds_top]
    refine (tendsto_sizeTransform_nhdsLT_top hR₀).congr' ?_
    filter_upwards [hIco] with x hx
    exact (ENNReal.ofReal_toReal (hfin x hx R₀)).symm
  set Y : ℝ → ℝ := fun x => ∑ i, y x i with hYdef
  have hYge : ∀ x ∈ Set.Ico x₀ xP, z x R₀ ≤ Y x := fun x hx =>
    Finset.single_le_sum (f := fun i => y x i) (fun i _ => (hzpos x hx i).le)
      (Finset.mem_univ (⟨R₀, hR₀C⟩ : {x // x ∈ C}))
  have hYtop : Tendsto Y (𝓝[<] xP) atTop :=
    tendsto_atTop_mono' _ (Filter.mem_of_superset hIco fun x hx => hYge x hx) hR₀top
  have hYpos : ∀ x ∈ Set.Ico x₀ xP, 0 < Y x := fun x hx =>
    lt_of_lt_of_le (hzpos x hx R₀) (hYge x hx)
  -- the Perron root of the limit block is one
  have hr1 : r = 1 :=
    Matrix.eq_one_of_vecMul_eq_smul_of_tendsto_sum_atTop (l := 𝓝[<] xP) hAlim
      (fun i => (tendsto_pi_nhds.1 hblim i).isBoundedUnder_le)
      (Filter.mem_of_superset hIco fun x hx => hbnn x hx)
      (Filter.mem_of_superset hIco fun x hx i => (hzpos x hx i).le)
      (Filter.mem_of_superset hIco fun x hx => hfixy x hx) hYtop hlv
      (funext fun j => by rw [Pi.smul_apply, smul_eq_mul]; exact hlA j)
  -- the direction of the transforms on `C`
  have hAv1 : ∀ i, (A xP *ᵥ v) i = 1 * v i := fun i => by rw [hAv i, hr1]
  have hdir0 := hirr.tendsto_inv_sum_smul_of_mulVec_le hv hAv1 hAlim (c := fun _ => 1)
    (y := y) tendsto_const_nhds
    (Filter.mem_of_superset hIco fun x hx i => (hzpos x hx i).le)
    (Filter.mem_of_superset hIco fun x hx h0 =>
      (hzpos x hx R₀).ne' (congrFun h0 ⟨R₀, hR₀C⟩))
    (Filter.mem_of_superset hIco fun x hx i => by
      have h := hfixy x hx i
      have := hbnn x hx i
      change (A x *ᵥ y x) i ≤ 1 * y x i
      linarith)
  set V' := ∑ i, v i with hV'def
  have hV' : 0 < V' := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  set v' : V → ℝ := fun S => if h : S ∈ C then v ⟨S, h⟩ else 0 with hv'def
  have hv'pos : ∀ S ∈ C, 0 < v' S := fun S hS => by simp only [hv'def, dif_pos hS]; exact hv _
  have hdir : ∀ S ∈ C, Tendsto (fun x => z x S / Y x) (𝓝[<] xP) (𝓝 (v' S / V')) := by
    intro S hS
    have h := tendsto_pi_nhds.1 hdir0 ⟨S, hS⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simp only [hv'def, dif_pos hS]
    refine (h.congr fun x => ?_).trans (le_of_eq ?_)
    · rw [inv_mul_eq_div]
    · rw [inv_mul_eq_div]
  -- the limit table
  set L : G.ProdFun := fun T p => if T ∈ C then
    a xP T p * (∑ S ∈ C, (G.mult T p S : ℝ) * v' S) / v' T else 0 with hLdef
  have hLC : ∀ T ∈ C, ∀ p : G.Production T,
      L T p = a xP T p * (∑ S ∈ C, (G.mult T p S : ℝ) * v' S) / v' T := fun T hT p => by
    simp only [hLdef, if_pos hT]
  have hAv' : ∀ T ∈ C, ∑ p : G.Production T, a xP T p * ∑ S ∈ C, (G.mult T p S : ℝ) * v' S =
      v' T := fun T hT => by
    have h := hAv1 ⟨T, hT⟩
    rw [one_mul] at h
    change ∑ j : {x // x ∈ C}, (∑ p : G.Production T, a xP T p * (G.mult T p j : ℝ)) * v j =
      v ⟨T, hT⟩ at h
    simp only [hv'def, dif_pos hT]
    rw [← h]
    have e : ∀ j : {x // x ∈ C}, (∑ p : G.Production T, a xP T p * (G.mult T p j : ℝ)) * v j =
        (∑ p : G.Production T, a xP T p * (G.mult T p j : ℝ)) * v' j := fun j => by
      simp only [hv'def, dif_pos j.2]
    rw [Finset.sum_congr rfl fun j _ => e j, hsumC (fun S =>
      (∑ p : G.Production T, a xP T p * (G.mult T p S : ℝ)) * v' S)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨L, fun T hT p => ?_,
    sum_eq_one_and_eq_zero_iff_isExit_of_eq_mul_div hcompC hk hapos hv'pos hAv' hLC⟩
  -- the rows converge
  rw [hLC T hT p]
  have heq : ∀ᶠ x in 𝓝[<] xP, a x T p * ((1 - (∑ S ∈ C, G.mult T p S : ℕ)) / Y x +
      ∑ S ∈ C, (G.mult T p S : ℝ) * (z x S / Y x)) / (z x T / Y x) =
      G.sizeTiltRows P x T p := by
    filter_upwards [hIco] with x hx
    rw [hrow x T hT p]
    have hY := (hYpos x hx).ne'
    have hz := (hzpos x hx T).ne'
    have hs : ∑ S ∈ C, (G.mult T p S : ℝ) * (z x S / Y x) =
        (∑ S ∈ C, (G.mult T p S : ℝ) * z x S) / Y x := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hs]
    field_simp
  have hlim : Tendsto (fun x => a x T p * ((1 - (∑ S ∈ C, G.mult T p S : ℕ)) / Y x +
      ∑ S ∈ C, (G.mult T p S : ℝ) * (z x S / Y x)) / (z x T / Y x)) (𝓝[<] xP)
      (𝓝 (a xP T p * (0 + ∑ S ∈ C, (G.mult T p S : ℝ) * (v' S / V')) / (v' T / V'))) :=
    ((ha T hT p).mul ((tendsto_const_nhds.div_atTop hYtop).add
      (tendsto_finsetSum _ fun S hS => (hdir S hS).const_mul _))).div (hdir T hT)
      (div_pos (hv'pos T hT) hV').ne'
  refine (hlim.congr' heq).trans (le_of_eq ?_)
  congr 1
  have hs : ∑ S ∈ C, (G.mult T p S : ℝ) * (v' S / V') =
      (∑ S ∈ C, (G.mult T p S : ℝ) * v' S) / V' := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hs, zero_add]
  have := (hv'pos T hT).ne'
  field_simp

/-- The skeleton chosen by the cut flag keeps the references inside a rule's component. -/
theorem cutIf_mult_of_mem_component (cut : Bool) {R S : V} (p : G.Production R)
    (h : S ∈ Condensation.component G R) : (G.cutIf cut).mult R p S = G.mult R p S := by
  cases cut
  · rfl
  · exact Condensation.cutGraph_mult_of_mem G p h

/-- **A divergent normaliser at the radius: the linear component and its exitless wall point**, on
either arm. On an admissible grammar, let `P` be proper, strictly positive and subcritical with a
finite radius of convergence x_P from `s`, and let `Z^{x_P}_{R₀} = ∞` while `Z^{x_P}_T < ∞` at every
rule strictly below `R₀`. Then the component `C` of `R₀` is linear; as `x ↑ x_P` the size-tilt rows
at the rules of `C` converge to a proper table `L` that vanishes exactly at the exits of `C`, is
positive at its stays and is stochastic on `C`; the share vectors read off the tilts converge at the
rules of `C` to n_R times the rows of `L`; and that limit is read off no proper, strictly positive,
subcritical law: the shares read off such a law are positive at some production of `C` where the
limit is zero. -/
theorem cutIf_linear_wall_limits {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {P : G.ProdFun}
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P)
    (hinf : G.sizeWall P s < ⊤) {R₀ : V}
    (hR₀ : BranchingGap.sizeTransform G P (G.sizeWall P s).toReal R₀ = ⊤)
    (hbelow : ∀ T, Condensation.StrictlyBelow G T R₀ →
      BranchingGap.sizeTransform G P (G.sizeWall P s).toReal T ≠ ⊤) :
    Condensation.IsLinearComponent G R₀ ∧
    ∃ L : G.ProdFun,
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Tendsto (fun x => G.sizeTiltRows P x R p) (𝓝[<] (G.sizeWall P s).toReal)
          (𝓝 (L R p))) ∧
      (∀ R ∈ Condensation.component G R₀, ∑ p : G.Production R, L R p = 1) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        (L R p = 0 ↔ Condensation.IsExit G R p)) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Condensation.IsStay G R p → 0 < L R p) ∧
      (∀ R ∈ Condensation.component G R₀,
        ∑ S ∈ Condensation.component G R₀, G.meanMatrix L R S = 1) ∧
      (∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
        Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p)
          (𝓝[<] (G.sizeWall P s).toReal) (𝓝 (G.n R * L R p))) ∧
      ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q → G.IsSubcriticalLaw Q →
        ∃ R ∈ Condensation.component G R₀, ∃ p : G.Production R,
          G.n R * L R p = 0 ∧ 0 < (G.cutIf cut).chartInv γ Q R p := by
  classical
  have hprod := hadm.productive
  have hlin := isLinearComponent_of_sizeTransform_eq_top hprod hadm.preconditioned hP hinf
    hR₀ hbelow
  obtain ⟨L, hrows, hsum, hzero, hstay, hstoch⟩ := exists_linear_wall_table hprod
    hadm.preconditioned hP hinf hR₀ hbelow
  refine ⟨hlin, L, hrows, hsum, hzero, hstay, hstoch, fun R hR p => ?_, fun Q hQ hQpos hQsub => ?_⟩
  swap
  · obtain ⟨R, hR, p, hp⟩ := Condensation.exists_isExit_of_productive G hprod R₀
    refine ⟨R, hR, p, by rw [(hzero R hR p).2 hp, mul_zero], ?_⟩
    exact (ChargedChartBijection.isShareVector_chartInv (G := G.cutIf cut) hadm.charge_pos hQ
      hQpos (isSubcriticalLaw_cutIf G cut hQ.1 hQsub)).1 R p
  set C := Condensation.component G R₀ with hCdef
  have hC : C ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents _ _).2 ⟨R₀, hlin.1, rfl⟩
  have hcompC : ∀ T ∈ C, Condensation.component G T = C := fun T hT =>
    CensusShape.component_eq_of_mem_cycComponents hC hT
  have hHmult : ∀ T ∈ C, ∀ (q : G.Production T), ∀ S ∈ C,
      (G.cutIf cut).mult T q S = G.mult T q S := fun T hT q S hS =>
    cutIf_mult_of_mem_component cut q (by rw [hcompC T hT]; exact hS)
  have hHM : ∀ T ∈ C, ∀ S ∈ C, (G.cutIf cut).meanMatrix L T S = G.meanMatrix L T S :=
    fun T hT S hS =>
      calc (G.cutIf cut).meanMatrix L T S
          = ∑ q : G.Production T, L T q * ((G.cutIf cut).mult T q S : ℝ) :=
            meanMatrix_apply (G.cutIf cut) L T S
        _ = ∑ q : G.Production T, L T q * (G.mult T q S : ℝ) := Finset.sum_congr rfl fun q _ =>
            congrArg (fun k : ℕ => L T q * (k : ℝ)) (hHmult T hT q S hS)
        _ = G.meanMatrix L T S := (meanMatrix_apply G L T S).symm
  have hL0 : ∀ T ∈ C, ∀ q : G.Production T, 0 ≤ L T q := fun T hT q => by
    by_cases hq : Condensation.IsStay G T q
    · exact (hstay T hT q hq).le
    · exact ((hzero T hT q).2 hq).symm.le
  -- the limit block is irreducible
  have hirr : (((G.cutIf cut).meanMatrix L).submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))).IsIrreducible := by
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ T ∈ C, ∀ q : G.Production T,
        Condensation.IsStay G T q → δ ≤ L T q := by
      refine ⟨C.inf' ⟨R₀, Condensation.mem_component_self G R₀⟩ fun T => Finset.univ.inf'
          (Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (G.n_pos T)))
          fun q => if Condensation.IsStay G T q then L T q else 1,
        (Finset.lt_inf'_iff _).2 fun T hT => (Finset.lt_inf'_iff _).2 fun q _ => ?_,
        fun T hT q hq => ?_⟩
      · split_ifs with hq
        exacts [hstay T hT q hq, one_pos]
      · refine (Finset.inf'_le _ hT).trans ((Finset.inf'_le _ (Finset.mem_univ q)).trans ?_)
        simp only [if_pos hq, le_refl]
    have hW : G.IsPositiveLaw (fun _ _ => δ) := fun _ _ => hδ
    refine Matrix.isIrreducible_of_le (isIrreducible_submatrix_meanMatrix hW hC) fun i j => ?_
    change G.meanMatrix (fun _ _ => δ) i j ≤ (G.cutIf cut).meanMatrix L i j
    rw [hHM i i.2 j j.2, meanMatrix_apply, meanMatrix_apply]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hm : G.mult i q j = 0
    · simp [hm]
    · exact mul_le_mul_of_nonneg_right (hδle i i.2 q ⟨j, by rw [hcompC i i.2]; exact j.2, hm⟩)
        (Nat.cast_nonneg _)
  -- the approach
  set xP := (G.sizeWall P s).toReal with hxPdef
  have hW : G.sizeWall P s = ENNReal.ofReal xP := (ENNReal.ofReal_toReal hinf.ne).symm
  have hxP : 0 < xP := toReal_sizeWall_pos hP.1.1 hinf
  have hsafe : ∀ᶠ x in 𝓝[<] xP, (G.cutIf cut).IsProperLaw (G.sizeTiltRows P x) ∧
      (G.cutIf cut).IsSubcriticalLaw (G.sizeTiltRows P x) := by
    filter_upwards [Ioo_mem_nhdsLT hxP] with x hx
    obtain ⟨h1, -, h3, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s hprod
      hadm.preconditioned P hP.1 hP.2.1 hP.2.2 x hx.1
      (by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hx.2)
    exact ⟨h1, isSubcriticalLaw_cutIf G cut h1.1 h3⟩
  have h := tendsto_chartInv_of_stochastic_block (G := G.cutIf cut)
    hadm.charge_pos ⟨R₀, Condensation.mem_component_self G R₀⟩
    (fun T hT => ⟨hL0 T hT, hsum T hT⟩) hirr
    (fun T hT => by rw [Finset.sum_congr rfl fun S hS => hHM T hT S hS]; exact hstoch T hT)
    (fun T hT q => hrows T hT q) hsafe hR p
  refine h.trans (le_of_eq ?_)
  congr 1
  have hk : ∑ S ∈ C, ((G.cutIf cut).mult R p S : ℝ) = (Condensation.stayMult G R p : ℝ) := by
    rw [Condensation.stayMult, hcompC R hR, Nat.cast_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [hHmult R hR p S hS]
  rw [hk]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hlin.2 R hR p) with h0 | h1
  · rw [(hzero R hR p).2 ((Condensation.isExit_iff_stayMult_eq_zero G R p).2 h0)]
    simp
  · rw [h1, Nat.cast_one, mul_one]
    rfl

end Linear

end Skeleton

end PricedGrammars
