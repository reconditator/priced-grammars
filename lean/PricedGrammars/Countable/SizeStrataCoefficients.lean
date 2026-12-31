/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.Lumping
public import PricedGrammars.Countable.OffspringSystem
import PricedGrammars.DerivationLaw.Census.OneRuleSizeLaw

/-!
# The size strata of a countable skeleton as coefficients

On a countable skeleton `G` with rows `Q`, the *size strata* `S_n(R) = Σ_{|τ| = n} Q(τ)` (the mass
of the finite derivations from `R` with `n` nodes, `CountableSkeleton.strataSum Q R n 1`) are read
through the size variable: the rows `c·Q` give every derivation the mass `c^{|τ|} Q(τ)`, so the
tree total of `c·Q` at `R` is the size series `Σ_n c^n S_n(R)`. Two consequences:

* a lumping keeps the size strata: if `Q` on `G` lumps onto `Q'` on `G'` along `π`, then `S_n(R)`
  under `Q` is `S_n(π R)` under `Q'` at every rule `R` whose finite derivations have finite total
  mass;
* with finitely many rules and finitely many productions at every rule, the size strata of a law are
  the coefficients of the tree function `y = z 𝔉_Q(y)` of its offspring polynomial system.

## Main results

* `CountableSkeleton.derivMass_const_mul` — `Q_c(τ) = c^{|τ|} Q(τ)` for the rows `c·Q`.
* `CountableSkeleton.tsum_derivMass_const_mul` — `Σ_τ (c·Q)(τ) = Σ_n c^n S_n(R)`; any rows.
* `CountableSkeleton.IsLumpingOf.const_mul` — a lumping of rows is a lumping of their multiples.
* `CountableSkeleton.IsLumpingOf.strataSum_one_eq` — a lumping keeps the size strata at every rule
  `R` with `q(R) < ∞` under `Q` (every rule, for a law).
* `CountableSkeleton.ProperLaw.strataSum_eq_ofReal_treeCoeff_offspringSystem` — on a skeleton with
  finitely many rules and finitely many productions at every rule, the size strata of a law are the
  tree coefficients of its offspring system.
* `ENNReal.eq_of_tsum_mul_pow_eq` — two power series with coefficients in `[0, ∞]` and finite sum
  that agree on `(0, 1)` have the same coefficients.

## Modeling decisions

* The rows are read, not formed: `c·Q` is a row function at which a series is evaluated, never a
  law installed on the grammar. Masses are in `[0, ∞]`; the tree coefficients are real and enter
  through `ENNReal.ofReal`.
* A size counts nodes (`CountableSkeleton.Derivation.nodeCount`), as in
  `CountableSkeleton.strataSum`.

## Scope

* The identification with tree coefficients is stated at finitely many rules (the polynomial
  system is indexed by a finite type) and finitely many productions at every rule (each rule has
  finitely many monomials); with infinitely many rules the strata are read through the tree total of
  `c·Q` only.
* The lumping statement assumes `q(R) < ∞` at the rule read (no claim where the masses diverge).
* No asymptotic is stated here.

## Tags

countable skeleton, size strata, total progeny, tree function, lumping
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- **Identity theorem for power series in `[0, ∞]`**: two coefficient sequences of finite sum
whose series agree at every `x ∈ (0, 1)` are equal. -/
theorem eq_of_tsum_mul_pow_eq {a b : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ⊤) (hb : ∑' n, b n ≠ ⊤)
    (h : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' n, ENNReal.ofReal x ^ n * a n = ∑' n, ENNReal.ofReal x ^ n * b n) : a = b := by
  have hat : ∀ n, a n ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top ha
  have hbt : ∀ n, b n ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hb
  have key : ∀ c : ℕ → ℝ≥0∞, (∀ n, c n ≠ ⊤) → ∀ x : ℝ, 0 ≤ x →
      (∑' n, ENNReal.ofReal x ^ n * c n).toReal = ∑' n, (c n).toReal * x ^ n := by
    intro c hc x hx
    rw [ENNReal.tsum_toReal_eq fun n => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hc n)]
    refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx, mul_comm]
  have hs : ∀ c : ℕ → ℝ≥0∞, ∑' n, c n ≠ ⊤ → Summable fun n => ‖(c n).toReal‖ * 1 ^ n := by
    intro c hc
    simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.summable_toReal hc
  have hab := _root_.eq_of_tsum_mul_pow_eq (a := fun n => (a n).toReal)
    (b := fun n => (b n).toReal) one_pos (hs a ha) (hs b hb) fun x hx => by
      rw [← key a hat x hx.1.le, ← key b hbt x hx.1.le, h x hx.1 hx.2]
  funext n
  rw [← ENNReal.ofReal_toReal (hat n), ← ENNReal.ofReal_toReal (hbt n)]
  exact congrArg ENNReal.ofReal (congrFun hab n)

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

/-- **The size variable**: under the rows `c·Q` a derivation has the mass `c^{|τ|} Q(τ)`. -/
theorem derivMass_const_mul (c : ℝ≥0∞) (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) :
    G.derivMass (fun R p => c * Q R p) τ = c ^ τ.nodeCount * G.derivMass Q τ := by
  induction τ with
  | node p ch ih =>
    rw [derivMass_node, derivMass_node, Derivation.nodeCount_node]
    simp only [ih, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, pow_one]
    ring

/-- **The size transform**: the total mass of the finite derivations from `R` under `c·Q` is the
size series `Σ_n c^n S_n(R)`; any rows. -/
theorem tsum_derivMass_const_mul (c : ℝ≥0∞) (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass (fun R p => c * Q R p) τ =
      ∑' n, c ^ n * G.strataSum Q R n 1 := by
  simp only [derivMass_const_mul, strataSum, ENNReal.rpow_one]
  calc ∑' τ : G.Derivation R, c ^ τ.nodeCount * G.derivMass Q τ
      = ∑' τ : G.Derivation R, ∑' n,
          (if τ.nodeCount = n then c ^ n * G.derivMass Q τ else 0) :=
        tsum_congr fun τ => by
          rw [tsum_eq_single τ.nodeCount fun n hn => if_neg fun h => hn h.symm, if_pos rfl]
    _ = ∑' n, ∑' τ : G.Derivation R,
          (if τ.nodeCount = n then c ^ n * G.derivMass Q τ else 0) := ENNReal.tsum_comm
    _ = ∑' n, c ^ n * ∑' τ : G.Derivation R,
          (if τ.nodeCount = n then G.derivMass Q τ else 0) := by
        refine tsum_congr fun n => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun τ => by split_ifs <;> simp

/-- **A lumping commutes with the size variable**: if `Q` lumps onto `Q'` along `π`, then `c·Q`
lumps onto `c·Q'`. -/
theorem IsLumpingOf.const_mul {G' : CountableSkeleton W} {π : V → W}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ a, G'.Production a → ℝ≥0∞}
    (h : G.IsLumpingOf G' π Q Q') (c : ℝ≥0∞) :
    G.IsLumpingOf G' π (fun R p => c * Q R p) (fun a p => c * Q' a p) := by
  have e : ∀ (P : Prop) [Decidable P] (x : ℝ≥0∞),
      (if P then c * x else 0) = c * if P then x else 0 := fun P _ x => by
    split_ifs <;> simp
  intro R k
  simp only [e, ENNReal.tsum_mul_left, h R k]

/-- **A lumping keeps the size strata**: if `Q` on `G` lumps onto `Q'` on `G'` along `π` and the
finite derivations from `R` have finite total mass, the mass of the derivations from `R` of size
`n` under `Q` is that of the derivations from `π R` of size `n` under `Q'`. -/
theorem IsLumpingOf.strataSum_one_eq {G' : CountableSkeleton W} {π : V → W}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ a, G'.Production a → ℝ≥0∞}
    (h : G.IsLumpingOf G' π Q Q') {R : V} (hR : G.extinctionVector Q R ≠ ⊤) (n : ℕ) :
    G.strataSum Q R n 1 = G'.strataSum Q' (π R) n 1 := by
  have hx : ∀ c : ℝ≥0∞, ∑' n, c ^ n * G.strataSum Q R n 1 =
      ∑' n, c ^ n * G'.strataSum Q' (π R) n 1 := fun c => by
    rw [← tsum_derivMass_const_mul, ← tsum_derivMass_const_mul, tsum_derivMass, tsum_derivMass,
      (h.const_mul c).extinctionVector_eq_comp]
    rfl
  have ha : ∑' n, G.strataSum Q R n 1 ≠ ⊤ := by
    have := tsum_derivMass_const_mul 1 Q R
    simp only [one_mul, one_pow] at this
    rwa [← this, tsum_derivMass]
  have hb : ∑' n, G'.strataSum Q' (π R) n 1 ≠ ⊤ := by
    simpa using (show ∑' n, (1 : ℝ≥0∞) ^ n * G'.strataSum Q' (π R) n 1 ≠ ⊤ by
      rw [← hx]; simpa using ha)
  exact congrFun (ENNReal.eq_of_tsum_mul_pow_eq ha hb fun x _ _ => hx _) n

/-- **The size strata are the tree coefficients** (at finitely many rules): on a skeleton with
finitely many rules and finitely many productions at every rule, the mass under a law `Q` of the
derivations from `R` of size `n` is the `n`-th coefficient of the coordinate `R` of the tree
function `y = z 𝔉_Q(y)` of the offspring polynomial system of `Q`. -/
theorem ProperLaw.strataSum_eq_ofReal_treeCoeff_offspringSystem [Fintype V]
    (hG : G.HasFiniteProductions) (Q : G.ProperLaw) (R : V) (n : ℕ) :
    G.strataSum Q.rows R n 1 = ENNReal.ofReal ((Q.offspringSystem hG).treeCoeff R n) := by
  set F := Q.offspringSystem hG with hFdef
  have hF : F.evalReal 1 = 1 := Q.isProbabilistic_offspringSystem hG
  have hτ : ∀ S : V, 0 ≤ (1 : V → ℝ) S := fun _ => zero_le_one
  have hsup : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ T, x * F.evalReal 1 T ≤ (1 : V → ℝ) T :=
    fun x hx T => by rw [hF]; simpa using hx.2
  -- the tree system of `x·Q` on real vectors of the cube
  have hgen : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ s : V → ℝ, s ∈ Set.Icc (0 : V → ℝ) 1 → ∀ T,
      G.generatingMap (fun R p => ENNReal.ofReal x * Q.rows R p)
        (fun S => ENNReal.ofReal (s S)) T = ENNReal.ofReal (x * F.evalReal s T) := by
    intro x hx s hs T
    have hle : G.generatingMap Q.rows (fun S => ENNReal.ofReal (s S)) T ≤ 1 := by
      calc G.generatingMap Q.rows (fun S => ENNReal.ofReal (s S)) T
          ≤ G.generatingMap Q.rows 1 T :=
            (G.generatingMap Q.rows).monotone (fun S => ENNReal.ofReal_le_one.2 (hs.2 S)) T
        _ = 1 := by rw [generatingMap_one]; rfl
    rw [ENNReal.ofReal_mul hx.1, Q.evalReal_offspringSystem hG hs T,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle), generatingMap_apply,
      generatingMap_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => mul_assoc _ _ _
  -- the iterates from zero are the Picard polynomials evaluated at `x`
  have hiter : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ j T,
      (G.generatingMap (fun R p => ENNReal.ofReal x * Q.rows R p))^[j] 0 T =
        ENNReal.ofReal ((F.treeIterate j T).eval x) := by
    intro x hx j
    induction j with
    | zero => intro T; simp
    | succ j ih =>
      intro T
      have hmem : (fun S => (F.treeIterate j S).eval x) ∈ Set.Icc (0 : V → ℝ) 1 :=
        ⟨fun S => (MonotonePolySystem.eval_treeIterate_mem_Icc hx.1 hτ (hsup x hx) j S).1,
          fun S => (MonotonePolySystem.eval_treeIterate_mem_Icc hx.1 hτ (hsup x hx) j S).2⟩
      rw [Function.iterate_succ_apply', funext ih, hgen x hx _ hmem,
        MonotonePolySystem.eval_treeIterate_succ]
  -- the real tree series and its equation
  set yx : ℝ → V → ℝ := fun x T => ∑' n, F.treeCoeff T n * x ^ n with hyx
  have hy0 : ∀ x, 0 ≤ x → ∀ T, 0 ≤ yx x T := fun x hx T =>
    tsum_nonneg fun n => mul_nonneg (F.treeCoeff_nonneg T n) (pow_nonneg hx n)
  have hyeq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ T, yx x T = x * F.evalReal (yx x) T := by
    intro x hx T
    have h := (MonotonePolySystem.treeFunction_eq_smul_evalComplex hx.1 hτ (hsup x hx)
      (z := (x : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1])).1
    have hc : F.treeFunction (x : ℂ) = fun S => ((yx x S : ℝ) : ℂ) := by
      funext S
      simp only [MonotonePolySystem.treeFunction, hyx, Complex.ofReal_tsum]
      push_cast
      rfl
    have he : F.evalComplex (fun S => ((yx x S : ℝ) : ℂ)) T =
        ((F.evalReal (yx x) T : ℝ) : ℂ) := by
      simp only [MonotonePolySystem.evalComplex, MonotonePolySystem.evalReal]
      push_cast
      rfl
    have h' := congrFun h T
    rw [hc, Pi.smul_apply, he, smul_eq_mul, ← Complex.ofReal_mul] at h'
    exact Complex.ofReal_injective h'
  -- the tree total of `x·Q` is the tree series
  have hZ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ T,
      G.extinctionVector (fun R p => ENNReal.ofReal x * Q.rows R p) T =
        ENNReal.ofReal (yx x T) := by
    intro x hx
    have hy1 : yx x ∈ Set.Icc (0 : V → ℝ) 1 := ⟨fun T => hy0 x hx.1 T,
      fun T => MonotonePolySystem.tsum_treeCoeff_mul_pow_le hx.1 hτ (hsup x hx) T⟩
    have hup : G.extinctionVector (fun R p => ENNReal.ofReal x * Q.rows R p) ≤
        fun T => ENNReal.ofReal (yx x T) :=
      extinctionVector_le_of_generatingMap_le fun T => by
        rw [hgen x hx _ hy1, ← hyeq x hx T]
    intro T
    have hne : G.extinctionVector (fun R p => ENNReal.ofReal x * Q.rows R p) T ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup T)
    refine le_antisymm (hup T) ((ENNReal.ofReal_le_iff_le_toReal hne).2 ?_)
    refine Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (F.treeCoeff_nonneg T n) (pow_nonneg hx.1 n)) fun N => ?_
    refine (MonotonePolySystem.sum_range_treeCoeff_mul_pow_le hx.1 N T).trans ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ← hiter x hx N T]
    exact iterate_generatingMap_zero_le _ N T
  -- compare the two series on `(0, 1)`
  have hser : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑' n, ENNReal.ofReal x ^ n * G.strataSum Q.rows R n 1 =
        ∑' n, ENNReal.ofReal x ^ n * ENNReal.ofReal (F.treeCoeff R n) := by
    intro x hx
    rw [← tsum_derivMass_const_mul, tsum_derivMass, hZ x hx R, hyx,
      ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (F.treeCoeff_nonneg R n) (pow_nonneg hx.1 n))
        (MonotonePolySystem.summable_treeCoeff_mul_pow hx.1 hτ (hsup x hx) R)]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (F.treeCoeff_nonneg R n), ENNReal.ofReal_pow hx.1, mul_comm]
  have h1 := hser 1 ⟨zero_le_one, le_rfl⟩
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at h1
  have ha : ∑' n, G.strataSum Q.rows R n 1 ≠ ⊤ := by
    have := (tsum_derivMass_const_mul 1 Q.rows R).symm.trans (tsum_derivMass _ R)
    simp only [one_mul, one_pow] at this
    rw [this]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)
  exact congrFun (ENNReal.eq_of_tsum_mul_pow_eq ha (h1 ▸ ha)
    fun x hx0 hx1 => hser x ⟨hx0.le, hx1.le⟩) n

end CountableSkeleton

end PricedGrammars
