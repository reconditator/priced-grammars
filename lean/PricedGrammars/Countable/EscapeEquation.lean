/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The escape equation and exactness at a solved charge

Let `x` be a solved charge (a fixed point of the charged operator finite and positive at every rule)
at shares `m` of share scale one at every rule, `P = P_x` its pricing output, `M = M_x` the mean
matrix, `d = d_x` the charge per node and `y = Γ̄^γ_P` the output's expected charge. Then `x = d + M
x`, and the *escape equation* splits `x = y + 𝔥` with `𝔥 = lim_n M^n x` finite and harmonic. The
spine at `x` (the Doob transform of `M` by `x`, killed at `R` with probability `d(R)/x(R)`) stops
with probability `y(R)/x(R)` and escapes with probability `esc(R) = 𝔥(R)/x(R)`. The shares are
*exact* at `x` when `𝔥 = 0`; this happens exactly when the spine stops almost surely, when `x`
is the least solution of `x = d + M x`, and when `M^n x → 0`. Sufficient conditions: a positive
least killing `𝔨_x = inf_R d(R)/x(R)` (then `M^n x ≤ (1 − 𝔨_x)^n x`); a bounded `x` under a
charge floor (then `𝔨_x ≥ γ_min/sup x`); and a vanishing product `Π_i (1 − κ(R_i))`, or a
divergent sum `Σ_i κ(R_i)`, along every infinite chain of references, for any lower bound `κ` of
the killing, in particular `κ = γ_min/x` (under a charge floor; so when `x` grows at most
linearly along the chains) and the terminal share `κ = sp_term`.

## Main definitions

* `CountableSkeleton.terminalShare` — `sp_term(R) = Σ_{p terminal} m_p`, the share of the
  terminal productions of a rule.

## Main results

All at a solved charge `x` (`IsSolvedCharge γ m x`), at any nonnegative function `γ` in place of the
charge (positivity is not used), on every countable skeleton; "share scale one" is
`IsClosedShareProfile m`.

* `CountableSkeleton.IsSolvedCharge.expectedCharge_add_harmonicPart` — at share scale one,
  `x = Γ̄^γ_{P_x} + 𝔥`.
* `CountableSkeleton.IsSolvedCharge.tendsto_meanMatrix_pow_smul` — at share scale one, `𝔥` is the
  limit of `M^n x`; `CountableSkeleton.IsSolvedCharge.harmonicPart_ne_top` — `𝔥` is finite;
  `CountableSkeleton.IsSolvedCharge.isHarmonic_harmonicPart` — at share scale one, `M 𝔥 = 𝔥`.
* `CountableSkeleton.IsSolvedCharge.tsum_green_spineKernel_mul_spineKilling` — the spine's
  absorbed mass from `R` is `Γ̄^γ_{P_x}(R)/x(R)`;
  `CountableSkeleton.IsSolvedCharge.expectedCharge_div_add_escapeProbability` — at share
  scale one, stop and escape probabilities add to one.
* `CountableSkeleton.IsSolvedCharge.isExactAt_iff_forall_tsum_green_spineKernel_mul_spineKilling`
  (the spine stops almost surely), `CountableSkeleton.IsSolvedCharge.isExactAt_iff_isLeast`,
  `CountableSkeleton.IsSolvedCharge.isExactAt_iff_tendsto` — at share scale one: exact iff the
  spine stops with probability one from every rule, iff `x` is the least solution of
  `x = d + M x`, iff `M^n x → 0` at every rule.
* `CountableSkeleton.IsSolvedCharge.meanMatrix_pow_smul_le`,
  `CountableSkeleton.IsSolvedCharge.tsum_spineKernel_pow_le`,
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_leastSpineKilling_pos` — at share scale one,
  `M^n x ≤ (1 − 𝔨_x)^n x`, the spine survives `n` steps with probability at most `(1 − 𝔨_x)^n`, and
  `𝔨_x > 0` gives exactness.
* `CountableSkeleton.IsSolvedCharge.leastCharge_div_iSup_le_leastSpineKilling` —
  `γ_min / sup x ≤ 𝔨_x` (no share-scale hypothesis);
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_hasChargeFloor_of_iSup_ne_top` — at share scale
  one, a charge floor and a bounded `x` give exactness.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_tendsto_prod` — at share scale one, for any
  `κ ≤ d/x`: if `Π_{i<n}(1 − κ(R_i)) → 0` along every infinite chain of references, the shares
  are exact.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_tendsto_prod_leastCharge_div`,
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_tendsto_prod_terminalShare` — the same with
  `κ = γ_min/x` and `κ = sp_term`;
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_tendsto_iSup_prod_leastCharge_div`,
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_tendsto_iSup_prod_terminalShare` — the forms
  where the products tend to zero uniformly over the reference paths from each rule.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_tsum_eq_top` — at share scale one, for any
  `κ ≤ d/x`: if `Σ_i κ(R_i) = ∞` along every infinite chain of references, the shares are exact;
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_tsum_inv_eq_top` (a charge floor and
  `Σ_i 1/x(R_i) = ∞`), `CountableSkeleton.IsSolvedCharge.isExactAt_of_le_add_mul` (a charge floor
  and `x(R_i) ≤ a + b·i`), `CountableSkeleton.IsSolvedCharge.isExactAt_of_tsum_terminalShare_eq_top`
  (`Σ_i sp_term(R_i) = ∞`, no floor).

## Modeling decisions

* **The objects are those of the harmonic-part module.** `𝔥` is `harmonicPart` (`⨅ n, M^n x`),
  exactness is `IsExactAt`, the spine is `spineKernel`, its killing at a rule is
  `spineKilling`, `esc` is `escapeProbability` and `𝔨_x` is `leastSpineKilling`. The probability
  that the spine *stops* from `R` is its absorbed mass `Σ_S G^𝔎(R,S)·d(S)/x(S)`, with `G^𝔎` the
  Green kernel of the spine kernel; this module builds no path space (on the spine's path law
  the probability that the spine stops is `CountableSkeleton.IsSolvedCharge.spinePathLaw_stop_eq`).
* **Reference paths.** An infinite chain of references is `ρ : ℕ → V` with `Refs (ρ i) (ρ (i+1))`
  for every `i`; a reference path of length `n` from `R` is such a `ρ` with `ρ 0 = R`
  constrained only for `i < n`. A step the spine takes with positive probability is a reference,
  so these are the paths the spine can follow.
* **The pathwise sufficient condition is proved analytically.** If the escape probability were
  positive at a rule, a chain of references along which it decays no faster than the products
  `Π(1 − κ)` is chosen step by step from the harmonic equation of `𝔥`; this contradicts the
  vanishing of the products along that chain.
* **Values in `[0, ∞]`.** Probabilities are values in `[0, ∞]` that the statements bound by one;
  `1 − κ` is truncated subtraction.

## Scope

The expected charge of `P_x` is `Γ̄^γ_{P_x}` by definition (the potential of the charge per node);
its equality with the expected node sum over finite derivations, where `P_x` finishes, is
`tsum_derivMass_mul_accumulatedCharge_eq`, not restated here. The escape equation, the exactness
criteria and the sufficient conditions all assume share scale one at every rule; at other shares
`d + M x = ms ⊙ x` holds instead
(`CountableSkeleton.IsSolvedCharge.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul`) and nothing
here applies. No converse of the sufficient conditions is proved. Chains with infinitely many rules
and their witnesses are not treated here.

## Tags

countable skeleton, escape equation, harmonic part, exact profile, spine, Doob transform,
killing, escape probability
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The terminal share** `sp_term(R) = Σ_{p ∈ out(R) terminal} m_p` of shares `m` at a rule:
the total share of the productions that reference no rule. -/
def terminalShare (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p : {p : G.Production R // G.IsTerminal p}, m R p

variable {G} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
  {x : V → ℝ≥0∞}

/-! ### The escape equation -/

/-- **The escape equation**: at a solved charge `x` of share scale one at every rule, `x` is the
expected charge `Γ̄^γ_{P_x}` of its pricing output plus the harmonic part `𝔥`. -/
theorem IsSolvedCharge.expectedCharge_add_harmonicPart (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    G.expectedCharge γ (G.pricingOutput γ m x) + G.harmonicPart γ m x = x :=
  NonnegKernel.potential_add_harmonicPart (hx.eq_chargePerNode_add_meanMatrix_smul hm)

/-- **The harmonic part is the limit of `M^n x`** at a solved charge of share scale one at every
rule. -/
theorem IsSolvedCharge.tendsto_meanMatrix_pow_smul (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    Tendsto (fun n => (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R) atTop
      (𝓝 (G.harmonicPart γ m x R)) := by
  have hanti := (NonnegKernel.isExcessive_of_eq
    (hx.eq_chargePerNode_add_meanMatrix_smul hm)).antitone_pow_smul
  rw [harmonicPart_apply]
  exact tendsto_atTop_iInf fun a b hab => hanti hab R

/-- **The harmonic part is finite**: it is at most the solved charge. -/
theorem IsSolvedCharge.harmonicPart_ne_top (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.harmonicPart γ m x R ≠ ⊤ :=
  ne_top_of_le_ne_top (hx.ne_top R) (NonnegKernel.harmonicPart_le _ _ R)

/-- **The harmonic part is harmonic**, `M 𝔥 = 𝔥`, at a solved charge of share scale one at every
rule. -/
theorem IsSolvedCharge.isHarmonic_harmonicPart (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    (G.meanMatrix (G.pricingOutput γ m x)).IsHarmonic (G.harmonicPart γ m x) :=
  (NonnegKernel.riesz_decomposition (hx.eq_chargePerNode_add_meanMatrix_smul hm) hx.ne_top).1

/-- **The spine stops with probability `y(R)/x(R)`**: at a solved charge, the absorbed mass of the
spine from `R` (the Green kernel of the spine kernel against the killings) is
`Γ̄^γ_{P_x}(R)/x(R)`. -/
theorem IsSolvedCharge.tsum_green_spineKernel_mul_spineKilling (hx : G.IsSolvedCharge γ m x)
    (R : V) :
    ∑' S, (G.spineKernel γ m x).green R S * G.spineKilling γ m x S =
      G.expectedCharge γ (G.pricingOutput γ m x) R / x R :=
  NonnegKernel.tsum_green_doobTransform_mul_div (fun S => (hx.pos S).ne') hx.ne_top _ R

/-- **Stop and escape probabilities add to one**: at a solved charge of share scale one at every
rule, `y(R)/x(R) + esc(R) = 1`. -/
theorem IsSolvedCharge.expectedCharge_div_add_escapeProbability (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    G.expectedCharge γ (G.pricingOutput γ m x) R / x R + G.escapeProbability γ m x R = 1 :=
  NonnegKernel.potential_div_add_harmonicPart_div (hx.eq_chargePerNode_add_meanMatrix_smul hm)
    (hx.pos R).ne' (hx.ne_top R)

/-! ### Exactness -/

/-- The harmonic part vanishes at a rule exactly when the escape probability does. Here `x` is a
solved charge at `m`. -/
theorem IsSolvedCharge.escapeProbability_eq_zero_iff (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.escapeProbability γ m x R = 0 ↔ G.harmonicPart γ m x R = 0 := by
  rw [escapeProbability_apply, ENNReal.div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (hx.ne_top R), Or.inl⟩

/-- **Exact iff the spine stops almost surely**: at a solved charge of share scale one at every
rule, `𝔥 = 0` iff the spine's absorbed mass is one from every rule. -/
theorem IsSolvedCharge.isExactAt_iff_forall_tsum_green_spineKernel_mul_spineKilling
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) :
    G.IsExactAt γ m x ↔
      ∀ R, ∑' S, (G.spineKernel γ m x).green R S * G.spineKilling γ m x S = 1 := by
  simp only [hx.tsum_green_spineKernel_mul_spineKilling, isExactAt_iff, funext_iff,
    Pi.zero_apply]
  refine forall_congr' fun R => ?_
  have hsum := hx.expectedCharge_div_add_escapeProbability hm R
  rw [← hx.escapeProbability_eq_zero_iff]
  constructor
  · intro h
    rwa [h, add_zero] at hsum
  · intro h
    rw [h] at hsum
    have := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
    exact this

/-- **Exact iff least**: at a solved charge of share scale one at every rule, `𝔥 = 0` iff `x` is
the least solution of `x = d_x + M_x x` in `[0, ∞]^V`. -/
theorem IsSolvedCharge.isExactAt_iff_isLeast (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    G.IsExactAt γ m x ↔
      IsLeast {z | z = G.chargePerNode γ (G.pricingOutput γ m x) +
        G.meanMatrix (G.pricingOutput γ m x) • z} x := by
  have heq := hx.eq_chargePerNode_add_meanMatrix_smul hm
  rw [isExactAt_iff, harmonicPart, NonnegKernel.harmonicPart_eq_zero_iff_eq_potential heq hx.ne_top]
  constructor
  · intro h
    have hl := NonnegKernel.isLeast_potential_of_eq (G.meanMatrix (G.pricingOutput γ m x))
      (G.chargePerNode γ (G.pricingOutput γ m x))
    rwa [← h] at hl
  · intro h
    exact h.unique (NonnegKernel.isLeast_potential_of_eq _ _)

/-- **Exact iff `M^n x → 0`**: at a solved charge of share scale one at every rule, `𝔥 = 0` iff
`(M_x^n x)(R) → 0` at every rule. -/
theorem IsSolvedCharge.isExactAt_iff_tendsto (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    G.IsExactAt γ m x ↔
      ∀ R, Tendsto (fun n => (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R) atTop (𝓝 0) :=
  NonnegKernel.harmonicPart_eq_zero_iff_tendsto
    (NonnegKernel.isExcessive_of_eq (hx.eq_chargePerNode_add_meanMatrix_smul hm))

/-! ### A positive least killing -/

/-- **One step of the mean matrix loses the killing**: at a solved charge of share scale
one at every rule, `(M_x x)(R) ≤ (1 − k)·x(R)` for every `k` at most the killing
`d_x(R)/x(R)`. -/
theorem IsSolvedCharge.meanMatrix_smul_apply_le_one_sub_mul (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {R : V} {k : ℝ≥0∞} (hk : k ≤ G.spineKilling γ m x R) :
    (G.meanMatrix (G.pricingOutput γ m x) • x) R ≤ (1 - k) * x R := by
  have heq := congrFun (hx.eq_chargePerNode_add_meanMatrix_smul hm) R
  rw [Pi.add_apply] at heq
  have hd : G.chargePerNode γ (G.pricingOutput γ m x) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top R) (heq.symm ▸ le_self_add)
  have hkx : k * x R ≤ G.chargePerNode γ (G.pricingOutput γ m x) R := by
    calc k * x R ≤ G.spineKilling γ m x R * x R := mul_le_mul_left hk _
      _ = _ := ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)
  have hMx : (G.meanMatrix (G.pricingOutput γ m x) • x) R =
      x R - G.chargePerNode γ (G.pricingOutput γ m x) R :=
    ENNReal.eq_sub_of_add_eq hd (by rw [add_comm]; exact heq.symm)
  rw [ENNReal.sub_mul fun _ _ => hx.ne_top R, one_mul, hMx]
  exact tsub_le_tsub_left hkx _

/-- **The mean matrix contracts `x` by the least killing**: at a solved charge of share
scale one at every rule, `M_x^n x ≤ (1 − 𝔨_x)^n x` for every `n`. -/
theorem IsSolvedCharge.meanMatrix_pow_smul_le (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (n : ℕ) :
    G.meanMatrix (G.pricingOutput γ m x) ^ n • x ≤ (1 - G.leastSpineKilling γ m x) ^ n • x :=
  NonnegKernel.pow_smul_le_pow_smul_of_smul_le
    (fun R => hx.meanMatrix_smul_apply_le_one_sub_mul hm (leastSpineKilling_le γ m x R)) n

/-- **The spine is geometric**: at a solved charge of share scale one at every rule, the spine
survives `n` steps from `R` with probability at most `(1 − 𝔨_x)^n`. -/
theorem IsSolvedCharge.tsum_spineKernel_pow_le (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (n : ℕ) (R : V) :
    ∑' S, (G.spineKernel γ m x ^ n) R S ≤ (1 - G.leastSpineKilling γ m x) ^ n := by
  rw [spineKernel, NonnegKernel.tsum_doobTransform_pow (fun S => (hx.pos S).ne') hx.ne_top]
  exact ENNReal.div_le_of_le_mul (hx.meanMatrix_pow_smul_le hm n R)

/-- **A positive least killing gives exactness**: at a solved charge of share scale one
at every rule, `𝔨_x > 0` gives `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_leastSpineKilling_pos (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (hk : 0 < G.leastSpineKilling γ m x) : G.IsExactAt γ m x :=
  (hx.isExactAt_iff_tendsto hm).mpr
    (NonnegKernel.tendsto_pow_smul_zero_of_le_smul
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hk.ne')
      (fun R => hx.meanMatrix_smul_apply_le_one_sub_mul hm (leastSpineKilling_le γ m x R))
      hx.ne_top)

/-- **A bounded solved charge has a least killing at least `γ_min / sup x`**, at every
solved charge. -/
theorem IsSolvedCharge.leastCharge_div_iSup_le_leastSpineKilling (hx : G.IsSolvedCharge γ m x) :
    G.leastCharge γ / ⨆ R, x R ≤ G.leastSpineKilling γ m x := by
  refine le_iInf fun R => ?_
  rw [spineKilling_apply, ← hx.pricedLaw_rows]
  exact ENNReal.div_le_div (ProperLaw.leastCharge_le_chargePerNode γ hx.pricedLaw R)
    (le_iSup x R)

/-- **A bounded solved charge under a charge floor is exact**, at share scale one at every
rule. -/
theorem IsSolvedCharge.isExactAt_of_hasChargeFloor_of_iSup_ne_top (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (hfl : G.HasChargeFloor γ) (hbdd : ⨆ R, x R ≠ ⊤) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_leastSpineKilling_pos hm
    ((ENNReal.div_pos ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne' hbdd).trans_le
      hx.leastCharge_div_iSup_le_leastSpineKilling)

/-! ### Vanishing products along chains of references -/

/-- **One step of the escape probability**: at a solved charge of share scale one at every rule
and for `κ` at most the killing at every rule, the escape probability at `R` is at most
`1 − κ(R)` times the largest escape probability at a rule `R` references. -/
theorem IsSolvedCharge.escapeProbability_le_mul_iSup (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {κ : V → ℝ≥0∞} (hκ : ∀ R, κ R ≤ G.spineKilling γ m x R)
    (R : V) :
    G.escapeProbability γ m x R ≤
      (1 - κ R) * ⨆ S, ⨆ (_ : G.Refs R S), G.escapeProbability γ m x S := by
  set s := ⨆ S, ⨆ (_ : G.Refs R S), G.escapeProbability γ m x S
  set M := G.meanMatrix (G.pricingOutput γ m x)
  have hharm := hx.isHarmonic_harmonicPart hm
  have hterm : ∀ S, M R S * G.harmonicPart γ m x S ≤ M R S * x S * s := by
    intro S
    by_cases hS : M R S = 0
    · simp [hS]
    · obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff _ R S).mp hS
      have hle : G.escapeProbability γ m x S ≤ s :=
        le_iSup₂_of_le (f := fun S (_ : G.Refs R S) => G.escapeProbability γ m x S) S ⟨p, hp⟩
          le_rfl
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      calc G.harmonicPart γ m x S
          = G.escapeProbability γ m x S * x S :=
            (ENNReal.div_mul_cancel (hx.pos S).ne' (hx.ne_top S)).symm
        _ ≤ s * x S := mul_le_mul_left hle _
        _ = x S * s := mul_comm _ _
  have hh : G.harmonicPart γ m x R ≤ (M • x) R * s := by
    calc G.harmonicPart γ m x R = (M • G.harmonicPart γ m x) R := (congrFun hharm R).symm
      _ ≤ ∑' S, M R S * x S * s := by
          rw [NonnegKernel.smul_apply]
          exact ENNReal.tsum_le_tsum hterm
      _ = (M • x) R * s := by rw [NonnegKernel.smul_apply, ENNReal.tsum_mul_right]
  have hMx := hx.meanMatrix_smul_apply_le_one_sub_mul hm (hκ R)
  rw [escapeProbability_apply]
  refine ENNReal.div_le_of_le_mul ?_
  calc G.harmonicPart γ m x R ≤ (M • x) R * s := hh
    _ ≤ (1 - κ R) * x R * s := mul_le_mul_left hMx _
    _ = (1 - κ R) * s * x R := by ring

/-- **The escape probability is at most one.** -/
theorem escapeProbability_le_one (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) : G.escapeProbability γ m x R ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact NonnegKernel.harmonicPart_le _ _ R)

/-- **Vanishing products along every chain of references give exactness**: at a solved charge of
share scale one at every rule, let `κ` lie below the killing `d_x/x` at every rule. If
along every infinite chain of references `R_0, R_1, …` the products `Π_{i<n}(1 − κ(R_i))` tend to
zero, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tendsto_prod (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {κ : V → ℝ≥0∞} (hκ : ∀ R, κ R ≤ G.spineKilling γ m x R)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) →
      Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - κ (ρ i))) atTop (𝓝 0)) :
    G.IsExactAt γ m x := by
  set f := G.escapeProbability γ m x
  rw [isExactAt_iff]
  funext R₀
  rw [Pi.zero_apply, ← hx.escapeProbability_eq_zero_iff]
  by_contra hc
  set c := f R₀
  have hc1 : c ≤ 1 := escapeProbability_le_one γ m x R₀
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hδ : ∀ n : ℕ, c * 2⁻¹ ^ (n + 2) ≠ 0 := fun n =>
    mul_ne_zero hc (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  -- one step: from a rule of positive escape probability, a referenced rule nearly attaining the
  -- bound of `escapeProbability_le_mul_iSup`
  have step : ∀ (n : ℕ) (R : V), f R ≠ 0 →
      ∃ S, G.Refs R S ∧ f R ≤ (1 - κ R) * f S + c * 2⁻¹ ^ (n + 2) := by
    intro n R hR
    have hfR : f R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (escapeProbability_le_one γ m x R)
    have hlt : f R - c * 2⁻¹ ^ (n + 2) < ⨆ S, ⨆ (_ : G.Refs R S), (1 - κ R) * f S := by
      refine (ENNReal.sub_lt_self hfR hR (hδ n)).trans_le ?_
      refine (hx.escapeProbability_le_mul_iSup hm hκ R).trans_eq ?_
      simp only [ENNReal.mul_iSup, f]
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hRS, hS⟩ := lt_iSup_iff.mp hS
    exact ⟨S, hRS, tsub_le_iff_right.mp hS.le⟩
  choose! next hnext using step
  let ρ : ℕ → V := fun n => Nat.rec R₀ (fun k R => next k R) n
  have hρ0 : ρ 0 = R₀ := rfl
  have hρs : ∀ n, ρ (n + 1) = next n (ρ n) := fun _ => rfl
  set P : ℕ → ℝ≥0∞ := fun n => ∏ i ∈ Finset.range n, (1 - κ (ρ i))
  have hP1 : ∀ n, P n ≤ 1 := fun n => Finset.prod_le_one' fun _ _ => tsub_le_self
  have h2 : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) + 2⁻¹ ^ (n + 2) = 2⁻¹ ^ (n + 1) := by
    intro n
    rw [pow_succ _ (n + 1), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  -- the invariant `c·(1/2 + 2^{-(n+1)}) ≤ P_n · f(ρ n)`
  have inv : ∀ n, c * (2⁻¹ + 2⁻¹ ^ (n + 1)) ≤ P n * f (ρ n) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, pow_one, ENNReal.inv_two_add_inv_two, mul_one, P,
        Finset.range_zero, Finset.prod_empty, one_mul, hρ0]
      exact le_rfl
    | succ n ih =>
      have hfn : f (ρ n) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, le_zero_iff, mul_eq_zero] at ih
        rcases ih with h | h
        · exact hc h
        · exact hhalf (add_eq_zero.mp h).1
      obtain ⟨-, hle⟩ := hnext n (ρ n) hfn
      rw [← hρs] at hle
      have key : P n * f (ρ n) ≤ P (n + 1) * f (ρ (n + 1)) + c * 2⁻¹ ^ (n + 2) := by
        calc P n * f (ρ n) ≤ P n * ((1 - κ (ρ n)) * f (ρ (n + 1)) + c * 2⁻¹ ^ (n + 2)) :=
              mul_le_mul_right hle _
          _ = P (n + 1) * f (ρ (n + 1)) + P n * (c * 2⁻¹ ^ (n + 2)) := by
              simp only [P, Finset.prod_range_succ]
              ring
          _ ≤ P (n + 1) * f (ρ (n + 1)) + c * 2⁻¹ ^ (n + 2) :=
              add_le_add le_rfl (mul_le_of_le_one_left' (hP1 n))
      have hsplit : c * (2⁻¹ + 2⁻¹ ^ (n + 1)) =
          c * (2⁻¹ + 2⁻¹ ^ (n + 1 + 1)) + c * 2⁻¹ ^ (n + 2) := by
        rw [← h2 n, ← mul_add, add_assoc]
      rw [hsplit] at ih
      exact (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top hctop (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)))).mp
        (ih.trans key)
  have hlow : ∀ n, c * 2⁻¹ ≤ P n := fun n =>
    calc c * 2⁻¹ ≤ c * (2⁻¹ + 2⁻¹ ^ (n + 1)) := mul_le_mul_right le_self_add _
      _ ≤ P n * f (ρ n) := inv n
      _ ≤ P n := mul_le_of_le_one_right' (escapeProbability_le_one γ m x _)
  have hfpos : ∀ n, f (ρ n) ≠ 0 := by
    intro n h0
    have := inv n
    rw [h0, mul_zero, le_zero_iff, mul_eq_zero] at this
    rcases this with h | h
    · exact hc h
    · exact hhalf (add_eq_zero.mp h).1
  have hchain : ∀ i, G.Refs (ρ i) (ρ (i + 1)) := fun i => by
    rw [hρs]
    exact (hnext i (ρ i) (hfpos i)).1
  have hlim : c * 2⁻¹ ≤ 0 := ge_of_tendsto' (hpath ρ hchain) hlow
  exact hc ((mul_eq_zero.mp (le_zero_iff.mp hlim)).resolve_right hhalf)

/-! ### The charge-floor and terminal-share conditions -/

/-- **`γ_min/x` lies below the killing** at every solved charge. -/
theorem IsSolvedCharge.leastCharge_div_le_spineKilling (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.leastCharge γ / x R ≤ G.spineKilling γ m x R := by
  rw [spineKilling_apply, ← hx.pricedLaw_rows]
  exact ENNReal.div_le_div_right (ProperLaw.leastCharge_le_chargePerNode γ hx.pricedLaw R) _

/-- **The terminal share lies below the killing** at every solved charge: a terminal
production stops the spine with probability one. -/
theorem IsSolvedCharge.terminalShare_le_spineKilling (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.terminalShare m R ≤ G.spineKilling γ m x R := by
  rw [spineKilling_apply, ENNReal.le_div_iff_mul_le (Or.inl (hx.pos R).ne')
    (Or.inl (hx.ne_top R)), terminalShare, ← ENNReal.tsum_mul_right, chargePerNode_apply]
  have hterm : ∀ p : {p : G.Production R // G.IsTerminal p},
      m R p.1 * x R = G.pricingOutput γ m x R p.1 * γ R p.1 := by
    rintro ⟨p, hp⟩
    have hγx : G.prodCharge γ x p = γ R p := by
      simp [prodCharge, show G.mult R p = 0 from hp]
    rw [← hx.pricingOutput_mul_prodCharge p, hγx]
  simp only [hterm]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun p => G.pricingOutput γ m x R p * γ R p)

/-- **The charge-floor condition, along chains**: at a solved charge of share scale one at every
rule, if `Π_{i<n}(1 − γ_min/x(R_i)) → 0` along every infinite chain of references, then
`𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tendsto_prod_leastCharge_div (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) →
      Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - G.leastCharge γ / x (ρ i))) atTop (𝓝 0)) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tendsto_prod hm hx.leastCharge_div_le_spineKilling hpath

/-- **The terminal-share condition, along chains**: at a solved charge of share scale one at every
rule, if `Π_{i<n}(1 − sp_term(R_i)) → 0` along every infinite chain of references, then
`𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tendsto_prod_terminalShare (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) →
      Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - G.terminalShare m (ρ i))) atTop (𝓝 0)) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tendsto_prod hm hx.terminalShare_le_spineKilling hpath

/-- **Uniform vanishing gives vanishing along every chain**: if, from every rule, the largest
product `Π_{i<n}(1 − κ(R_i))` over the reference paths `R_0 … R_n` from that rule tends to zero,
then the products tend to zero along every infinite chain of references. -/
theorem tendsto_prod_of_tendsto_iSup_prod {κ : V → ℝ≥0∞}
    (hunif : ∀ R, Tendsto (fun n => ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))), ∏ i ∈ Finset.range n, (1 - κ (ρ i))) atTop (𝓝 0))
    (ρ : ℕ → V) (hρ : ∀ i, G.Refs (ρ i) (ρ (i + 1))) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - κ (ρ i))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif (ρ 0))
    (fun _ => zero_le) fun n => ?_
  have hle : ∀ i < n, G.Refs (ρ i) (ρ (i + 1)) := fun i _ => hρ i
  refine le_iSup_of_le ρ ?_
  refine le_iSup_of_le rfl ?_
  exact le_iSup_of_le hle le_rfl

/-- **The charge-floor condition, uniformly**: at a solved charge of share scale one at every rule,
if from every rule the products `Π_{i<n}(1 − γ_min/x(R_i))` tend to zero uniformly over the
reference paths `R_0 … R_n` from it, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tendsto_iSup_prod_leastCharge_div
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m)
    (hunif : ∀ R, Tendsto (fun n => ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))),
        ∏ i ∈ Finset.range n, (1 - G.leastCharge γ / x (ρ i))) atTop (𝓝 0)) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tendsto_prod_leastCharge_div hm
    (tendsto_prod_of_tendsto_iSup_prod (κ := fun R => G.leastCharge γ / x R) hunif)

/-- **The terminal-share condition, uniformly**: at a solved charge of share scale one at every
rule, if from every rule the products `Π_{i<n}(1 − sp_term(R_i))` tend to zero uniformly over the
reference paths `R_0 … R_n` from it, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tendsto_iSup_prod_terminalShare
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m)
    (hunif : ∀ R, Tendsto (fun n => ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))),
        ∏ i ∈ Finset.range n, (1 - G.terminalShare m (ρ i))) atTop (𝓝 0)) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tendsto_prod_terminalShare hm
    (tendsto_prod_of_tendsto_iSup_prod (κ := G.terminalShare m) hunif)

/-! ### Divergent sums along chains of references -/

/-- **The killing is at most one** at a solved charge of share scale one at every
rule. -/
theorem IsSolvedCharge.spineKilling_le_one (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) : G.spineKilling γ m x R ≤ 1 := by
  have heq := congrFun (hx.eq_chargePerNode_add_meanMatrix_smul hm) R
  rw [Pi.add_apply] at heq
  rw [spineKilling_apply]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact heq.symm ▸ le_self_add)

/-- **Divergent sums along every chain of references give exactness**: at a solved charge of
share scale one at every rule, let `κ` lie below the killing at every rule. If
`Σ_i κ(R_i) = ∞` along every infinite chain of references, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tsum_eq_top (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {κ : V → ℝ≥0∞} (hκ : ∀ R, κ R ≤ G.spineKilling γ m x R)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) → ∑' i, κ (ρ i) = ⊤) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tendsto_prod hm hκ fun ρ hρ =>
    ENNReal.tendsto_prod_one_sub_of_tsum_eq_top
      (fun _ => (hκ _).trans (hx.spineKilling_le_one hm _)) (hpath ρ hρ)

/-- **The charge-floor condition in sum form**: at a solved charge of share scale one at every
rule, under a charge floor, if `Σ_i 1/x(R_i) = ∞` along every infinite chain of references, then
`𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tsum_inv_eq_top (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (hfl : G.HasChargeFloor γ)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) → ∑' i, (x (ρ i))⁻¹ = ⊤) :
    G.IsExactAt γ m x := by
  refine hx.isExactAt_of_tsum_eq_top hm hx.leastCharge_div_le_spineKilling fun ρ hρ => ?_
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_left, hpath ρ hρ,
    ENNReal.mul_top ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne']

/-- **The charge-floor condition under at most linear growth**: at a solved charge of share scale
one at every rule, under a charge floor, if along every infinite chain of references
`x(R_i) ≤ a + b·i` for some finite `a, b`, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_le_add_mul (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (hfl : G.HasChargeFloor γ)
    (hlin : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) →
      ∃ a b : ℝ≥0∞, a ≠ ⊤ ∧ b ≠ ⊤ ∧ ∀ i : ℕ, x (ρ i) ≤ a + b * i) :
    G.IsExactAt γ m x := by
  refine hx.isExactAt_of_tsum_inv_eq_top hm hfl fun ρ hρ => ?_
  obtain ⟨a, b, ha, hb, hle⟩ := hlin ρ hρ
  exact top_unique ((ENNReal.tsum_inv_add_mul_eq_top ha hb).symm.le.trans
    (ENNReal.tsum_le_tsum fun i => ENNReal.inv_le_inv.mpr (hle i)))

/-- **The terminal-share condition in sum form**: at a solved charge of share scale one at every
rule, if `Σ_i sp_term(R_i) = ∞` along every infinite chain of references, then `𝔥 = 0`. -/
theorem IsSolvedCharge.isExactAt_of_tsum_terminalShare_eq_top (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m)
    (hpath : ∀ ρ : ℕ → V, (∀ i, G.Refs (ρ i) (ρ (i + 1))) →
      ∑' i, G.terminalShare m (ρ i) = ⊤) :
    G.IsExactAt γ m x :=
  hx.isExactAt_of_tsum_eq_top hm hx.terminalShare_le_spineKilling hpath

end CountableSkeleton

end PricedGrammars

end
