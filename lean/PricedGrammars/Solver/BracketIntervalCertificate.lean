/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Sweep.Ramp.IntervalCertificate
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Solver.ChargedBracketEnclosure

/-!
# The interval certificate from a bracket of the solve

The certificate of a widening grid is read off the stratum sums `S_n(β) = Σ_{|τ|=n} P(τ)^β` of the
rows a grammar draws. Those rows are the pricing output `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))` at the
fixed point `Γ̄` of the charged operator, and in practice `Γ̄` is known only inside a bracket
`Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi`: a subsolution below and a supersolution above. This file turns such a bracket
into a certificate that is safe at every step and exact in the limit.

1. **Row bounds from a bracket.** The fixed point lies in the bracket, the solved charge through a
   production `Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S)` is nondecreasing in `Γ̄`, so
   `P̲(p|R) = m_p·Γ̄^lo(R)/(n_R·γ_{Γ̄^hi}(p)) ≤ P(p|R)` and
   `P(p|R) ≤ min(1, m_p·Γ̄^hi(R)/(n_R·γ_{Γ̄^lo}(p))) = P̄(p|R)`, with `γ_{Γ̄^lo}`, `γ_{Γ̄^hi}` the
   production charges at `Γ̄^lo`, `Γ̄^hi`.
2. **Strata are monotone in the rows.** Each derivation's probability is a product of row entries,
   so at nonnegative rows and a nonnegative order the stratum sums computed from `P̲` and `P̄`
   bracket those of `P`.
3. **The interval certificate is safe.** Read with the lower strata in the denominators and the
   upper strata in the numerators (`WideningGrid.intervalCertExponent`), the grid certifies at most
   what the exact strata certify, and the counting bound holds at its reading.
4. **It converges.** As the bracket closes, the row bounds converge to the rows, the stratum sums at
   a fixed size converge (a finite sum of products of row entries), and the interval certificate
   converges to the certificate.

## Main results

* `Skeleton.strataSum_le_strataSum`, `Skeleton.strataSum_row_bracket` — the stratum
  sum is monotone in nonnegative rows at nonnegative orders.
* `Skeleton.intervalCertExponent_bounds` — at priced rows and a horizon above one, with nonnegative
  row bounds and any lower and upper strata bracketing the strata of the bounds: the interval
  certificate lies between `0` and the certificate, and certifies the count wherever a tuple
  qualifies in interval form.
* `Skeleton.PricedGrammar.bracket_row_bounds` — a subsolution and a supersolution bracket the
  solved charges and give the row bounds above, on any skeleton.
* `Skeleton.PricedGrammar.tendsto_bracket_rows` — as the bracket closes, the row bounds
  converge to the pricing output.
* `Skeleton.tendsto_intervalCertExponent_strataSum` — nonnegative row bounds on either side of the
  rows, converging to them, give interval certificates that converge to the certificate.
* `Skeleton.PricedGrammar.tendsto_intervalCertExponent_bracket`,
  `Skeleton.CutPricing.tendsto_intervalCertExponent_bracket` — the interval certificate
  built from a closing bracket converges to the certificate, at a priced grammar and at the drawn
  rows of a cut pricing.

## Modeling decisions

1. **Rows, not laws.** The stratum sums are read at arbitrary nonnegative rows: the bounds `P̲`,
   `P̄` are not laws (their rows need not sum to one) and nothing here draws from them. They are
   computed from the pricing coordinates (charge, shares, bracket), never by editing a probability.
2. **Any skeleton for the bracket.** The row bounds of a bracket are stated for a priced grammar
   of an arbitrary skeleton, so the drawn rows of a cut pricing (the output of a priced grammar of
   the cut skeleton, read on the productions of the full skeleton) are the same statement on the
   cut skeleton; the strata of the drawn rows are read on the full skeleton.
3. **Any filter.** The convergence statements are stated along an arbitrary filter; a sequence of
   brackets is the filter `atTop` on `ℕ`.
4. **The upper bound is capped at one.** `P̄ = min(1, ·)`: the pricing output is at most one, so the
   cap keeps `P̄` a bound, and `P̄` still converges to the output
   (`Skeleton.PricedGrammar.tendsto_bracket_rows`).

## Scope

1. **No rate.** The convergence is qualitative: nothing here bounds the certificate's error by the
   width of the bracket.
2. **The counting bound needs a qualifying tuple.** As for the certificate itself, at a horizon
   where no tuple qualifies the interval certificate is `0` and no count is certified.
3. **No computation model.** Outward rounding of the strata is represented by any lower and upper
   strata bracketing the strata of the row bounds; nothing here models the arithmetic.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Stratum sums as finite sums, monotone and continuous in the rows -/

/-- **The stratum sum is monotone in the rows**: at nonnegative rows `Q ≤ Q'` and a nonnegative
order, every derivation is at least as likely under `Q'`, so its powered probability is at least as
large. -/
theorem strataSum_le_strataSum {Q Q' : G.ProdFun} (h0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hle : ∀ R (p : G.Production R), Q R p ≤ Q' R p) (s : V) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    G.strataSum Q s n β ≤ G.strataSum Q' s n β := by
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs
  · have h := prob_le_pow_mul_prob (Q' := Q') (ε := 0) h0
      (fun T p => by rw [add_zero, one_mul]; exact hle T p) τ
    rw [add_zero, one_pow, one_mul] at h
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hβ
  · exact le_rfl

/-- **Row bounds bracket the stratum sums.** At nonnegative lower rows `P̲ ≤ P ≤ P̄`, the stratum
sums computed from `P̲` and from `P̄` bracket those of `P` at every size and every nonnegative
order. -/
theorem strataSum_row_bracket {Plo P Phi : G.ProdFun} (hlo0 : ∀ R (p : G.Production R), 0 ≤ Plo R p)
    (hlo : ∀ R (p : G.Production R), Plo R p ≤ P R p) (hhi : ∀ R (p : G.Production R), P R p ≤ Phi R
        p)
    (s : V) :
    ∀ (n : ℕ) (β : ℝ), 0 ≤ β →
      G.strataSum Plo s n β ≤ G.strataSum P s n β ∧
      G.strataSum P s n β ≤ G.strataSum Phi s n β := fun n _ hβ =>
  ⟨strataSum_le_strataSum hlo0 hlo s n hβ,
    strataSum_le_strataSum (fun R p => (hlo0 R p).trans (hlo R p)) hhi s n hβ⟩

/-! ### The interval certificate at priced rows -/

/-- **The interval certificate at row bounds is safe.** At drawn rows `P` on a skeleton and a
horizon `x > 1`, with nonnegative row bounds `P̲ ≤ P ≤ P̄` and any lower strata `L` below the strata
of `P̲` and upper strata `U` above the strata of `P̄` (at every size and nonnegative order): the
interval certificate is nonnegative, never exceeds the certificate of the strata of `P`, and
wherever some tuple qualifies in interval form, `x ^ (interval certificate) ≤ ν(x)`, `ν` the
counting function of `P` from the start. -/
theorem intervalCertExponent_bounds [DecidableEq V] {P Plo Phi : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hlo0 : ∀ R (p : G.Production R), 0 ≤ Plo R p)
    (hlo : ∀ R (p : G.Production R), Plo R p ≤ P R p) (hhi : ∀ R (p : G.Production R), P R p ≤ Phi R
        p)
    (s : V) (g : WideningGrid) {x : ℝ} (hx : 1 < x) (L U : ℕ → ℝ → ℝ≥0∞)
    (hL : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → L n β ≤ G.strataSum Plo s n β)
    (hU : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → G.strataSum Phi s n β ≤ U n β) :
    0 ≤ g.intervalCertExponent L U x ∧
      g.intervalCertExponent L U x ≤ g.flooredCertExponent (G.strataSum P s) x ∧
      ((∃ t ∈ g.gridTuples x, WideningGrid.Qualifies (WideningGrid.intervalStrata L U t.β) x t) →
        x ^ g.intervalCertExponent L U x ≤ (G.countingFunction P s x : ℝ)) := by
  have hLS : ∀ n b, 0 < b → L n b ≤ G.strataSum P s n b := fun n b hb =>
    (hL n b hb.le).trans (strataSum_le_strataSum hlo0 hlo s n hb.le)
  have hSU : ∀ n b, 0 < b → G.strataSum P s n b ≤ U n b := fun n b hb =>
    (strataSum_le_strataSum (fun R p => (hlo0 R p).trans (hlo R p)) hhi s n hb.le).trans
      (hU n b hb.le)
  have hS : ∀ n b, 0 < b → G.strataSum P s n b ≠ ⊤ := fun n _ hb =>
    strataSum_ne_top_of_nonneg P s n hb.le
  have hle := WideningGrid.intervalCertExponent_le_flooredCertExponent g x hLS hSU hS
  refine ⟨WideningGrid.intervalCertExponent_nonneg g L U x, hle, fun h => ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hx.le hle).trans
    (CertificateFloor.rpow_flooredCertExponent_le_countingFunction hP s g hx
      (WideningGrid.exists_qualifies_of_exists_qualifies_intervalStrata hLS hSU hS h))

/-- **Converging row bounds give a converging interval certificate.** Along any filter, let
nonnegative row bounds `P̲ i ≤ P ≤ P̄ i` converge entry by entry to `P`. Then the interval
certificates read from the stratum sums of `P̲ i` and `P̄ i` converge to the certificate of the
stratum sums of `P`. -/
theorem tendsto_intervalCertExponent_strataSum {ι : Type*} {l : Filter ι}
    {Plo Phi : ι → G.ProdFun} {P : G.ProdFun} (h0 : ∀ i R (p : G.Production R), 0 ≤ Plo i R p)
    (hlo : ∀ i R (p : G.Production R), Plo i R p ≤ P R p) (hhi : ∀ i R (p : G.Production R), P R p
        ≤ Phi i R p)
    (hPlo : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (P R p)))
    (hPhi : ∀ R (p : G.Production R), Tendsto (fun i => Phi i R p) l (𝓝 (P R p)))
    (s : V) (g : WideningGrid) (x : ℝ) :
    Tendsto (fun i => g.intervalCertExponent (G.strataSum (Plo i) s) (G.strataSum (Phi i) s) x) l
      (𝓝 (g.flooredCertExponent (G.strataSum P s) x)) :=
  WideningGrid.tendsto_intervalCertExponent g x
    (fun n _ hb => strataSum_ne_top_of_nonneg P s n hb.le)
    (fun i n _ hb => strataSum_le_strataSum (h0 i) (hlo i) s n hb.le)
    (fun i n _ hb => strataSum_le_strataSum (fun R p => (h0 i R p).trans (hlo i R p)) (hhi i) s n
      hb.le)
    (fun n b _ => tendsto_strataSum hPlo s n b) (fun n b _ => tendsto_strataSum hPhi s n b)

/-! ### Row bounds from a bracket of the solve -/

namespace PricedGrammar

/-- **A bracket of the solve gives row bounds.** At a priced grammar of any skeleton, a subsolution
`Γ̄^lo` and a supersolution `Γ̄^hi` of the charged operator at its charge and shares bracket its
solved charges, `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi`, and bound its output row by row:
`m_p·Γ̄^lo(R)/(n_R·γ_{Γ̄^hi}(p)) ≤ P(p|R) ≤ min(1, m_p·Γ̄^hi(R)/(n_R·γ_{Γ̄^lo}(p))) ≤ 1`, with
`γ_{Γ̄^lo}`, `γ_{Γ̄^hi}` the production charges at `Γ̄^lo`, `Γ̄^hi`. Here `m_p` is the share of `p`
and `n_R` the number of productions of `R`. -/
theorem bracket_row_bounds (P : G.PricedGrammar) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    Γlo ≤ P.solvedCharge ∧ P.solvedCharge ≤ Γhi ∧
    ∀ (R : V) (p : G.Production R),
      P.shares R p * Γlo R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γhi R p) ≤ P.output R p ∧
      P.output R p ≤
        min 1 (P.shares R p * Γhi R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γlo R p)) ∧
      min 1 (P.shares R p * Γhi R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γlo R p)) ≤ 1 := by
  have hγ := P.charge_pos
  have hm := P.isShareVector.1
  have h1 : Γlo ≤ P.solvedCharge :=
      ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hlo
    P.isFixedPoint.isSupersolution
  have h2 : P.solvedCharge ≤ Γhi :=
      ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
    P.isFixedPoint.isSubsolution hhi
  refine ⟨h1, h2, fun R p => ⟨?_, le_min (PoweredComponent.apply_le_one P.output_isProperLaw p) ?_,
    min_le_left _ _⟩⟩
  · exact bracketLower_le_pricingOutput hγ hm hlo.1 h1 h2 R p
  · exact pricingOutput_le_bracketUpper hγ hm hlo.1 h1 h2 R p

/-- **The lower row bound of a bracket is nonnegative** at every production of a priced grammar.
Here a bracket pairs a subsolution with a supersolution of the charged operator at the grammar's
charge and shares. -/
theorem bracket_lower_row_nonneg (P : G.PricedGrammar) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (R : V) (p : G.Production R) :
    0 ≤ P.shares R p * Γlo R / ((G.n R : ℝ) * G.prodChargeFun P.charge Γhi R p) :=
  div_nonneg (mul_nonneg (P.isShareVector.1 R p).le (hlo.1 R))
    (mul_nonneg (Nat.cast_nonneg _) (prodCharge_pos_of_pos_charge P.charge_pos hhi.1 p).le)

/-- **The row bounds converge as the bracket closes.** Along any filter, let `Γ̄^lo i` be
subsolutions and `Γ̄^hi i` supersolutions at the charge and shares of a priced grammar, with
`Γ̄^hi i − Γ̄^lo i → 0`. Then both bracket the solved charges, so both converge to them, and at
every production the lower row bound `m_p·Γ̄^lo i(R)/(n_R·γ_{Γ̄^hi i}(p))` and the upper row bound
`min(1, m_p·Γ̄^hi i(R)/(n_R·γ_{Γ̄^lo i}(p)))` converge to the output `P(p|R)`. Here `m_p` is the
share of `p` and `n_R` the number of productions of `R`, and `γ_{Γ̄^lo i}`, `γ_{Γ̄^hi i}` are the
production charges at `Γ̄^lo i`, `Γ̄^hi i`. -/
theorem tendsto_bracket_rows {ι : Type*} {l : Filter ι} (P : G.PricedGrammar)
    (Γlo Γhi : ι → V → ℝ) (hlo : ∀ i, G.IsSubsolution P.charge P.shares (Γlo i))
    (hhi : ∀ i, G.IsSupersolution P.charge P.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) (R : V) (p : G.Production R) :
    Tendsto (fun i =>
        P.shares R p * Γlo i R / ((G.n R : ℝ) * G.prodChargeFun P.charge (Γhi i) R p))
        l (𝓝 (P.output R p)) ∧
      Tendsto (fun i => min 1 (P.shares R p * Γhi i R /
        ((G.n R : ℝ) * G.prodChargeFun P.charge (Γlo i) R p))) l (𝓝 (P.output R p)) := by
  have hW := fun i => bracket_row_bounds P (Γlo i) (Γhi i) (hlo i) (hhi i)
  have hc : ∀ S, Tendsto (fun i => Γhi i S - Γlo i S) l (𝓝 0) := fun S =>
    tendsto_pi_nhds.1 hclose S
  have tlo : ∀ S, Tendsto (fun i => Γlo i S) l (𝓝 (P.solvedCharge S)) := by
    intro S
    have h := (tendsto_const_nhds (x := P.solvedCharge S)).sub (hc S)
    rw [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun i => ?_)
      (fun i => (hW i).1 S)
    have := (hW i).2.1 S
    simp only
    linarith
  have thi : ∀ S, Tendsto (fun i => Γhi i S) l (𝓝 (P.solvedCharge S)) := by
    intro S
    have h := (tendsto_const_nhds (x := P.solvedCharge S)).add (hc S)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => (hW i).2.1 S)
      (fun i => ?_)
    have := (hW i).1 S
    simp only
    linarith
  have tw : ∀ Γ' : ι → V → ℝ, (∀ S, Tendsto (fun i => Γ' i S) l (𝓝 (P.solvedCharge S))) →
      Tendsto (fun i => G.prodChargeFun P.charge (Γ' i) R p) l
        (𝓝 (G.prodChargeFun P.charge P.solvedCharge R p)) := by
    intro Γ' hΓ'
    simp only [prodChargeFun_apply]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => (hΓ' S).const_mul _)
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
  have hw : 0 < G.prodChargeFun P.charge P.solvedCharge R p :=
    prodCharge_pos_of_pos_charge P.charge_pos P.isFixedPoint.1 p
  have hout : P.output R p =
      P.shares R p * P.solvedCharge R / ((G.n R : ℝ)
          * G.prodChargeFun P.charge P.solvedCharge R p) := rfl
  refine ⟨?_, ?_⟩
  · rw [hout]
    exact ((tlo R).const_mul _).div ((tw Γhi thi).const_mul _) (mul_pos hn hw).ne'
  · have h1 : Tendsto (fun i => P.shares R p * Γhi i R /
        ((G.n R : ℝ) * G.prodChargeFun P.charge (Γlo i) R p)) l (𝓝 (P.output R p)) := by
      rw [hout]
      exact ((thi R).const_mul _).div ((tw Γlo tlo).const_mul _) (mul_pos hn hw).ne'
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min h1
    rwa [min_eq_right (PoweredComponent.apply_le_one P.output_isProperLaw p)] at h2

/-- **The interval certificate of a closing bracket converges to the certificate**, at a priced
grammar. Along any filter, let `Γ̄^lo i` be subsolutions and `Γ̄^hi i` supersolutions at the charge
and shares of a priced grammar with `Γ̄^hi i − Γ̄^lo i → 0`. The interval certificate read from the
stratum sums of the row bounds of the bracket converges to the certificate of the stratum sums of
the output. -/
theorem tendsto_intervalCertExponent_bracket {ι : Type*} {l : Filter ι} (P : G.PricedGrammar)
    (s : V) (g : WideningGrid) (x : ℝ) (Γlo Γhi : ι → V → ℝ)
    (hlo : ∀ i, G.IsSubsolution P.charge P.shares (Γlo i))
    (hhi : ∀ i, G.IsSupersolution P.charge P.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) :
    Tendsto (fun i => g.intervalCertExponent
        (G.strataSum (fun R p =>
          P.shares R p * Γlo i R / ((G.n R : ℝ) * G.prodChargeFun P.charge (Γhi i) R p)) s)
        (G.strataSum (fun R p =>
          min 1 (P.shares R p * Γhi i R / ((G.n R : ℝ)
              * G.prodChargeFun P.charge (Γlo i) R p))) s)
        x)
      l (𝓝 (g.flooredCertExponent (G.strataSum P.output s) x)) :=
  tendsto_intervalCertExponent_strataSum
    (fun i R p => bracket_lower_row_nonneg P (hlo i) (hhi i) R p)
    (fun i R p => ((bracket_row_bounds P (Γlo i) (Γhi i) (hlo i) (hhi i)).2.2 R p).1)
    (fun i R p => ((bracket_row_bounds P (Γlo i) (Γhi i) (hlo i) (hhi i)).2.2 R p).2.1)
    (fun R p => (tendsto_bracket_rows P Γlo Γhi hlo hhi hclose R p).1)
    (fun R p => (tendsto_bracket_rows P Γlo Γhi hlo hhi hclose R p).2) s g x

end PricedGrammar

namespace CutPricing

variable [DecidableEq V]

/-- **The interval certificate of a closing bracket converges to the certificate**, at the drawn
rows of a cut pricing. Along any filter, let `Γ̄^lo i` be subsolutions and `Γ̄^hi i` supersolutions
of the charged operator of the cut skeleton at the cut pricing's charge and shares, with
`Γ̄^hi i − Γ̄^lo i → 0`. The interval certificate read from the stratum sums, on the full skeleton,
of the row bounds of the bracket converges to the certificate of the stratum sums of the drawn rows.
-/
theorem tendsto_intervalCertExponent_bracket {ι : Type*} {l : Filter ι} (cp : G.CutPricing)
    (s : V) (g : WideningGrid) (x : ℝ) (Γlo Γhi : ι → V → ℝ)
    (hlo : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γlo i))
    (hhi : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) :
    Tendsto (fun i => g.intervalCertExponent
        (G.strataSum (fun R p => cp.shares R p * Γlo i R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge (Γhi i) R p)) s)
        (G.strataSum (fun R p => min 1 (cp.shares R p * Γhi i R /
          ((G.n R : ℝ) * (Condensation.cutGraph G).prodChargeFun cp.charge (Γlo i) R p))) s)
        x)
      l (𝓝 (g.flooredCertExponent (G.strataSum cp.drawnRows s) x)) :=
  tendsto_intervalCertExponent_strataSum (G := G)
    (fun i R p => PricedGrammar.bracket_lower_row_nonneg cp (hlo i) (hhi i) R p)
    (fun i R p => ((PricedGrammar.bracket_row_bounds cp (Γlo i) (Γhi i) (hlo i) (hhi i)).2.2 R
      p).1)
    (fun i R p => ((PricedGrammar.bracket_row_bounds cp (Γlo i) (Γhi i) (hlo i) (hhi i)).2.2 R
      p).2.1)
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γlo Γhi hlo hhi hclose R p).1)
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γlo Γhi hlo hhi hclose R p).2) s g x

end CutPricing

end Skeleton

end PricedGrammars
