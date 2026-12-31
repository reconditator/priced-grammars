/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Classical.Analysis.ENNRealProductBounds
import PricedGrammars.Countable.LocalSurvival

/-!
# No open block at finitely many rules

On finitely many rules, for a strictly positive law with irreducible mean matrix and any nonempty
set `V₀` of rules, the killed region's tree system at a factor `s ∈ (0, 1)` per reference into `V₀`
has a single fixed point in `[0, 1]^V`: the infimum of its iterates from `𝟙` is its tree total.
Hence the finite-leaf mass is the row mass at every rule of `V₀`: the open-block bit is zero,
whatever the local rate.

## Main results

* `CountableSkeleton.iInf_iterate_eq_extinctionVector_killedRegion` — `V` finite, `Q` strictly
  positive, `M_Q` irreducible, `V₀` nonempty, `0 < s < 1`: the infimum of the iterates from `𝟙` of
  the killed region's tree system at a factor `s` per reference into `V₀` is its tree total.
* `CountableSkeleton.not_hasOpenBlock_of_isIrreducible` — `V` finite, `Q` strictly positive,
  `M_Q` irreducible, `V₀` nonempty: no open block at `V₀`. No local rate and no productivity is
  assumed.

## Modeling decisions

* **Two fixed points, one line.** The limit `g` from `𝟙` and the least fixed point `r` are fixed
  points with `r ≤ g`; the tree system is superlinear beyond `g` on the line through `r` and `g`
  (`Finsupp.prod_pow_superlinear`), so `g + ε (g − r)` is a subsolution. On finitely many rules
  `g < 1` uniformly off `V₀` (every rule reaches `V₀`, and each reference into `V₀` costs a factor
  `s < 1`), so for a small `ε > 0` that subsolution lies in `[0, 1]^V` and below `g`: `g = r`.
* The finite-leaf mass is a supremum over `s < 1`; each `s` is raised to `max s (1/2)`, which only
  increases the limit from `𝟙`.

## Scope

* Finitely many rules are used for the uniform bound `g ≤ θ < 1` off `V₀`; at countably many rules
  the statement is not claimed.

## Tags

countable skeleton, finitely many rules, killed region, open block, fixed point, superlinear
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- For a law and `s ≤ 1`, the table with a factor `s` per reference into `V₀` has rows of total
at most one. -/
theorem tsum_mul_pow_degree_le_one (Q : G.ProperLaw) (V₀ : Set V) {s : ℝ≥0∞} (hs : s ≤ 1)
    (T : V) : ∑' p, Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree ≤ 1 :=
  (ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right' (pow_le_one₀ zero_le hs)).trans
    (Q.tsum_rows T).le

open Classical in
/-- At `s < 1`, a rule with a production of a strictly positive law that references `V₀` has the
killed region's tree system, at a factor `s` per reference into `V₀`, below one at every vector at
most `𝟙`. -/
theorem killedRegion_generatingMap_lt_one {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (V₀ : Set V) {s : ℝ≥0∞} (hs : s < 1) {x : V → ℝ≥0∞} (hx : x ≤ 1) {T U : V}
    {p : G.Production T} (hp : G.mult T p U ≠ 0) (hU : U ∈ V₀) :
    (G.killedRegion V₀).generatingMap
      (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) x T < 1 := by
  have hQtop : Q.rows T p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw T).coe_le_one p)
  have hdeg : 1 ≤ ((G.mult T p).filter (· ∈ V₀)).degree := by
    have h1 : 1 ≤ ((G.mult T p).filter (· ∈ V₀)) U := by
      rw [Finsupp.filter_apply_pos _ _ hU]
      exact Nat.one_le_iff_ne_zero.2 hp
    exact h1.trans (Finsupp.le_degree _ _)
  have hlt : Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree < Q.rows T p := by
    have hpow : s ^ ((G.mult T p).filter (· ∈ V₀)).degree < 1 :=
      pow_lt_one₀ zero_le hs (by omega)
    have h := ENNReal.mul_lt_mul_left (hQ T p).ne' hQtop hpow
    simpa [mul_comm] using h
  rw [generatingMap_apply]
  calc ∑' p', Q.rows T p' * s ^ ((G.mult T p').filter (· ∈ V₀)).degree *
        ((G.killedRegion V₀).mult T p').prod (fun S k => x S ^ k)
      ≤ ∑' p', Q.rows T p' * s ^ ((G.mult T p').filter (· ∈ V₀)).degree :=
        ENNReal.tsum_le_tsum fun p' => mul_le_of_le_one_right'
          (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (hx S))
    _ < ∑' p', Q.rows T p' := ENNReal.tsum_lt_tsum (i := p)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_mul_pow_degree_le_one Q V₀ hs.le T))
        (fun p' => mul_le_of_le_one_right' (pow_le_one₀ zero_le hs.le)) hlt
    _ = 1 := Q.tsum_rows T

open Classical in
/-- **At finitely many rules the infimum of the killed region's iterates from `𝟙` is its least fixed
point**: for a strictly positive law with `M_Q` irreducible, a nonempty set `V₀` and `0 < s < 1`,
the infimum of the iterates from `𝟙` of the killed region's tree system at a factor `s` per
reference into `V₀` is its tree total. By superlinearity of the tree system beyond its two fixed
points. -/
theorem iInf_iterate_eq_extinctionVector_killedRegion [Finite V] {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {V₀ : Set V}
    (hne : V₀.Nonempty) {s : ℝ≥0∞} (hs0 : 0 < s) (hs1 : s < 1) :
    ⨅ n, ((G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 =
      (G.killedRegion V₀).extinctionVector
        (fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) := by
  set P : ∀ T, G.Production T → ℝ≥0∞ :=
    fun T p => Q.rows T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree with hPdef
  set K := (G.killedRegion V₀).generatingMap P with hK
  have hP1 : ∀ T, ∑' p, P T p ≤ 1 := tsum_mul_pow_degree_le_one Q V₀ hs1.le
  have hit1 : ∀ n, K^[n] 1 ≤ 1 := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro T
      calc K (K^[n] 1) T ≤ K 1 T := K.monotone ih T
        _ ≤ 1 := by
          rw [hK, generatingMap_apply]
          simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
          exact hP1 T
  have hanti : Antitone fun n => K^[n] 1 := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply]
    exact K.monotone.iterate n (hit1 1)
  set g := ⨅ n, K^[n] 1 with hgdef
  set r := (G.killedRegion V₀).extinctionVector P with hrdef
  have hg1 : g ≤ 1 := iInf_le_of_le 0 le_rfl
  have hgfix : K g = g := by
    rw [hgdef, hK, generatingMap_iInf (G := G.killedRegion V₀) hP1 hanti hit1]
    refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun n => (iInf_le _ (n + 1)).trans_eq ?_)
    · cases n with
      | zero => exact (iInf_le _ 0).trans (by simpa [Pi.le_def] using hit1 1)
      | succ n => exact (iInf_le _ n).trans_eq (Function.iterate_succ_apply' _ _ _).symm
    · exact (Function.iterate_succ_apply' _ _ _)
  have hrfix : K r = r := generatingMap_extinctionVector (G := G.killedRegion V₀) P
  have hrg : r ≤ g := le_iInf fun n => extinctionVector_le_iterate_one Q V₀ hs1.le n
  -- `K` reads only the rules outside `V₀`
  have hread : ∀ {x y : V → ℝ≥0∞}, (∀ S, S ∉ V₀ → x S = y S) → K x = K y := fun {x y} hxy => by
    funext T
    rw [hK, generatingMap_apply, generatingMap_apply]
    refine tsum_congr fun p => congrArg _ (Finsupp.prod_congr fun S hS => ?_)
    have hS' : S ∉ V₀ := by
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply] at hS
      intro h
      exact hS (if_pos h)
    rw [hxy S hS']
  -- `g < 1` off `V₀`, uniformly
  have hglt : ∀ T, T ∉ V₀ → g T < 1 := by
    obtain ⟨U₀, hU₀⟩ := hne
    intro T hT
    have hreach : G.Reach T U₀ :=
      ((isIrreducible_meanMatrix_iff hQ).1 hirr T U₀).to_reflTransGen
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hU₀ hT
    | @head T T' hTT' _ ih =>
      obtain ⟨p, hp⟩ := hTT'
      rw [← hgfix]
      by_cases hT' : T' ∈ V₀
      · exact killedRegion_generatingMap_lt_one hQ V₀ hs1 hg1 hp hT'
      · refine generatingMap_lt_one (G := G.killedRegion V₀) (hP1 T) hg1 (S := T') (p := p) ?_ ?_
          (ih hT')
        · exact mul_ne_zero (hQ T p).ne' (pow_ne_zero _ hs0.ne')
        · rw [killedRegion_mult_apply, if_neg hT']
          exact hp
  have : Fintype V := Fintype.ofFinite V
  set θ := (Finset.univ.filter fun T => T ∉ V₀).sup g with hθdef
  have hθ : θ < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun T hT =>
    hglt T (Finset.mem_filter.1 hT).2
  have hgθ : ∀ T, T ∉ V₀ → g T ≤ θ := fun T hT =>
    Finset.le_sup (f := g) (Finset.mem_filter.2 ⟨Finset.mem_univ T, hT⟩)
  set ε := 1 - θ with hεdef
  have hε1 : ε ≤ 1 := tsub_le_self
  have hε0 : ε ≠ 0 := (tsub_pos_of_lt hθ).ne'
  have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  set z : V → ℝ≥0∞ := fun T => if T ∈ V₀ then 0 else g T + ε * (g T - r T) with hzdef
  have hz1 : z ≤ 1 := fun T => by
    simp only [hzdef]
    split_ifs with hT
    · exact zero_le
    · calc g T + ε * (g T - r T) ≤ θ + ε * 1 :=
            add_le_add (hgθ T hT) (mul_le_mul' le_rfl (tsub_le_self.trans (hg1 T)))
        _ = 1 := by rw [mul_one, hεdef, add_tsub_cancel_of_le hθ.le]
  have hzK : z ≤ K z := fun T => by
    by_cases hT : T ∈ V₀
    · simp [hzdef, hT]
    · have hzT : z T = g T + ε * (g T - r T) := if_neg hT
      have hsum : (1 + ε) * g T ≤ K z T + ε * r T := by
        conv_lhs => rw [← hgfix]
        conv_rhs => rw [← hrfix]
        rw [hK, generatingMap_apply, generatingMap_apply, generatingMap_apply,
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun p => ?_
        have hzprod : ((G.killedRegion V₀).mult T p).prod (fun S k => z S ^ k) =
            ((G.killedRegion V₀).mult T p).prod
              (fun S k => (g S + ε * (g S - r S)) ^ k) := by
          refine Finsupp.prod_congr fun S hS => ?_
          have hS' : S ∉ V₀ := by
            rw [Finsupp.mem_support_iff, killedRegion_mult_apply] at hS
            intro h
            exact hS (if_pos h)
          simp [hzdef, hS']
        rw [hzprod]
        calc (1 + ε) * (P T p * ((G.killedRegion V₀).mult T p).prod fun S k => g S ^ k)
            = P T p * ((1 + ε) * ((G.killedRegion V₀).mult T p).prod fun S k => g S ^ k) := by
              ring
          _ ≤ P T p * ((((G.killedRegion V₀).mult T p).prod
                fun S k => (g S + ε * (g S - r S)) ^ k) +
              ε * ((G.killedRegion V₀).mult T p).prod fun S k => r S ^ k) :=
              mul_le_mul' le_rfl (Finsupp.prod_pow_superlinear _ hrg hg1 hε1)
          _ = _ := by ring
      have hrT : ε * r T ≠ ⊤ :=
        ENNReal.mul_ne_top hεt (ne_top_of_le_ne_top ENNReal.one_ne_top ((hrg T).trans (hg1 T)))
      refine (ENNReal.add_le_add_iff_right hrT).1 ?_
      rw [hzT, add_assoc, ← mul_add, tsub_add_cancel_of_le (hrg T)]
      calc g T + ε * g T = (1 + ε) * g T := by ring
        _ ≤ K z T + ε * r T := hsum
  have hzg : z ≤ g := le_iInf fun n => by
    have h1 : z ≤ K^[n] z := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hzK.trans (K.monotone ih)
    exact h1.trans (K.monotone.iterate n hz1)
  have hoff : ∀ T, T ∉ V₀ → g T = r T := fun T hT => by
    have h := hzg T
    simp only [hzdef, if_neg hT] at h
    have hgt : g T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 T)
    have h0 : ε * (g T - r T) = 0 := by
      have h' : g T + ε * (g T - r T) ≤ g T + 0 := by rwa [add_zero]
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hgt).1 h')
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hε0
    · exact le_antisymm (tsub_eq_zero_iff_le.1 h) (hrg T)
  funext T
  by_cases hT : T ∈ V₀
  · rw [← hgfix, ← hrfix]
    exact congrFun (hread hoff) T
  · exact hoff T hT

open Classical in
/-- **No open block at finitely many rules**: on finitely many rules, for a strictly positive law
with `M_Q` irreducible, every nonempty set `V₀` has no open block: the finite-leaf mass is the
row mass at every rule of `V₀`. No local rate is assumed. -/
theorem not_hasOpenBlock_of_isIrreducible [Finite V] {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {V₀ : Set V} (hne : V₀.Nonempty) :
    ¬ G.HasOpenBlock Q.rows V₀ := by
  rintro ⟨R, -, hR⟩
  refine hR (tsub_eq_zero_of_le (iSup_le fun s => ?_))
  -- raise `s` to `s' ∈ (0, 1)`
  set s' : ℝ≥0∞ := max (s : ℝ≥0∞) 2⁻¹ with hs'
  have hs'0 : 0 < s' := lt_max_of_lt_right (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
  have hs'1 : s' < 1 := max_lt s.2 (ENNReal.inv_lt_one.2 (by norm_num))
  have hmono : ∀ {a b : ℝ≥0∞}, a ≤ b → ∀ x : V → ℝ≥0∞,
      (G.killedRegion V₀).generatingMap
          (fun T p => Q.rows T p * a ^ ((G.mult T p).filter (· ∈ V₀)).degree) x ≤
        (G.killedRegion V₀).generatingMap
          (fun T p => Q.rows T p * b ^ ((G.mult T p).filter (· ∈ V₀)).degree) x :=
    fun {a b} hab x T => by
      rw [generatingMap_apply, generatingMap_apply]
      exact ENNReal.tsum_le_tsum fun p =>
        mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hab _)) le_rfl
  have hiter : ∀ n, ((G.killedRegion V₀).generatingMap
      (fun T p => Q.rows T p * (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 ≤
      ((G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * s' ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hmono (le_max_left _ _) _).trans ((OrderHom.monotone _) ih)
  calc ⨅ n, ((G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * (s : ℝ≥0∞) ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 R
      ≤ ⨅ n, ((G.killedRegion V₀).generatingMap
        (fun T p => Q.rows T p * s' ^ ((G.mult T p).filter (· ∈ V₀)).degree))^[n] 1 R :=
        iInf_mono fun n => hiter n R
    _ = (G.killedRegion V₀).extinctionVector
        (fun T p => Q.rows T p * s' ^ ((G.mult T p).filter (· ∈ V₀)).degree) R := by
        rw [← iInf_iterate_eq_extinctionVector_killedRegion hQ hirr hne hs'0 hs'1, iInf_apply]
    _ ≤ (G.killedRegion V₀).extinctionVector Q.rows R := by
        refine extinctionVector_le_of_generatingMap_le (fun T => ?_) R
        refine (hmono (show s' ≤ 1 from hs'1.le) _ T).trans ?_
        simp only [one_pow, mul_one]
        rw [generatingMap_extinctionVector]
    _ = G.rowMass Q.rows V₀ R := by rw [rowMass_eq_extinctionVector]

end CountableSkeleton

end PricedGrammars

end
