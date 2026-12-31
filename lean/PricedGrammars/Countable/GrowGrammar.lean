/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.RuleCut

/-!
# The grow grammar at rules with countably many productions

The *grow grammar* `G^{≤K}` of a countable skeleton at the cap `K` copies every rule `R` at every
depth `d` from which a derivation of `R` fits under the cap, `depth R + d ≤ K` (`depth` the
productive depth, the least height of a derivation), and keeps at the copy `(R, d)` the
productions of `R` whose children all fit one level down: each child `S` is productive with
`depth S + d + 1 ≤ K`. The kept production references `(S, d + 1)` with the multiplicity of `S`.
At depth `K − 1` only terminal productions are kept. A copy keeps at least the witness production
of `R`, so every rule has a production; a rule may have countably many productions.

At a share profile `sp` the grow grammar is read under KEEP: the copy `(R, d)` takes `R`'s shares
restricted to its kept productions and rescaled to share scale one. Its least fixed point at
`(R, d)` depends on `K − d` alone: it is the *grow value* `z_{K−d}(R)`, computed by the recursion
`z_0 = 0`, `z_{n+1} = Φ_{sp,n+1}(z_n)` with `Φ_{sp,n}` the charged operator of `G` at the shares
kept at level `n` (`growKeptShares`).

## Main definitions

* `CountableSkeleton.IsGrowKept` — a production kept `n` levels above the cap.
* `CountableSkeleton.GrowRule`, `CountableSkeleton.growGrammar` — the kept copies and the grow
  grammar at the cap `K`.
* `CountableSkeleton.growCharge`, `CountableSkeleton.growShares` — the charge copied to every copy
  and the KEEP shares (kept shares rescaled).
* `CountableSkeleton.growKeptShares` — the rescaled kept shares of `G` at level `n`.
* `CountableSkeleton.growValue` — the grow values `z_n`.

## Main results

* `CountableSkeleton.growGrammar_mult_apply` — the copy of `p` at depth `d` references `(S, d + 1)`
  exactly `c_p(S)` times and no copy at another depth.
* `CountableSkeleton.chargedLfp_growGrammar` — the least fixed point of the grow grammar
  at the copy `(R, d)` is the grow value `z_{K−d}(R)`; any charge, any shares.
* `CountableSkeleton.growGrammar_pricingOutput` — the pricing output of the grow grammar at its
  least fixed point, at a copy with `m + 1` levels left, is `sp'_p·z_{m+1}(R)/γ_{z_m}(p)` with
  `sp'` the rescaled kept shares (`growShares_eq_growKeptShares`).

## Modeling decisions

* **Rules are the kept copies.** `GrowRule K` is the set of pairs `(R, d)` with `R` productive and
  `depth R + d ≤ K`; copies `(R, d)` at which `R` has no derivation of height at most `K − d` are
  absent, so every rule has a production. The copies are not restricted to those reached from
  `(s, 0)`: a copy's pricing reads only the copies below it, so the start's pricing is the same.
* **KEEP rescales shares, not probabilities.** The KEEP shares at `(R, d)` are `sp_p / S(R, d)`,
  `S(R, d)` the kept share mass; they are shares of the grow grammar, and the probabilities are
  the pricing output read off them.
* **The grow values on all of `V`.** `growValue γ sp n R` is defined at every rule; at a level
  `n ≥ 1`, at a rule with no production kept there, it takes the value `⊤` (an empty harmonic sum),
  which no kept production reads.

## Scope

The definitions and the identification of the least fixed point with the grow values. The limit
of the grow values as the cap grows is a separate statement.

## Tags

countable skeleton, grow grammar, depth limit, KEEP, kept shares, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **A production kept `n` levels above the cap**: every child is productive of productive depth
below `n` (has a derivation of height at most `n − 1`). At `n = 1` exactly the terminal
productions. -/
def IsGrowKept (n : ℕ) {R : V} (p : G.Production R) : Prop :=
  ∀ S, G.mult R p S ≠ 0 → G.IsProductive S ∧ G.depth S < n

/-- **The kept copies at the cap `K`**: pairs `(R, d)` with `R` productive and
`depth R + d ≤ K`. -/
abbrev GrowRule (K : ℕ) : Type _ := {x : V × ℕ // G.IsProductive x.1 ∧ G.depth x.1 + x.2 ≤ K}

variable {G}

/-- The witness production of a productive rule is kept at every level at least its productive
depth. -/
theorem isGrowKept_witnessProduction {R : V} (h : G.IsProductive R) {n : ℕ}
    (hn : G.depth R ≤ n) : G.IsGrowKept n (G.witnessProduction h) := fun _ hS =>
  ⟨(G.witnessProduction_spec h hS).1, (G.witnessProduction_spec h hS).2.trans_le hn⟩

/-- A child of a production kept at the copy `(R, d)` has its copy at depth `d + 1`. -/
theorem growRule_child {K : ℕ} (x : G.GrowRule K) {p : G.Production x.1.1}
    (hp : G.IsGrowKept (K - x.1.2) p) {y : V × ℕ}
    (hy : (G.mult x.1.1 p).embDomain (depthEmbedding (x.1.2 + 1)) y ≠ 0) :
    G.IsProductive y.1 ∧ G.depth y.1 + y.2 ≤ K := by
  obtain ⟨S, j⟩ := y
  by_cases hj : j = x.1.2 + 1
  · subst hj
    have hS : G.mult x.1.1 p S ≠ 0 := by
      rwa [show (S, x.1.2 + 1) = depthEmbedding (x.1.2 + 1) S from rfl,
        Finsupp.embDomain_apply_self] at hy
    obtain ⟨hprod, hdep⟩ := hp S hS
    have := x.2.2
    refine ⟨hprod, ?_⟩
    have := G.depth_pos x.2.1
    simp only at hdep ⊢
    omega
  · exact absurd (Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨T, hT⟩ =>
      hj (congrArg Prod.snd hT).symm) hy

variable (G)

/-- **The grow grammar at the cap `K`**: rules the kept copies, at `(R, d)` the productions of `R`
kept `K − d` levels above the cap, the copy of `p` referencing `(S, d + 1)` with multiplicity
`c_p(S)`. -/
abbrev growGrammar (K : ℕ) : CountableSkeleton (G.GrowRule K) where
  Production x := {p : G.Production x.1.1 // G.IsGrowKept (K - x.1.2) p}
  countable _ := inferInstance
  nonempty x := ⟨⟨G.witnessProduction x.2.1, isGrowKept_witnessProduction x.2.1 (by
    have := x.2.2
    omega)⟩⟩
  mult x p := ((G.mult x.1.1 p.1).embDomain (depthEmbedding (x.1.2 + 1))).subtypeDomain
    fun y => G.IsProductive y.1 ∧ G.depth y.1 + y.2 ≤ K

/-- **The charge of the grow grammar**: every copy of `p` carries `γ(p)`. -/
def growCharge (K : ℕ) (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ x, (G.growGrammar K).Production x → ℝ≥0 :=
  fun x p => γ x.1.1 p.1

/-- **The KEEP shares of the grow grammar**: at the copy `(R, d)` the shares of the kept
productions rescaled to share scale one, `sp_p / Σ_{q kept} sp_q`. The quotient is in `[0, ∞]`:
`0/0` and `a/∞` read `0`. -/
def growShares (K : ℕ) (sp : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ x, (G.growGrammar K).Production x → ℝ≥0∞ :=
  fun x p => sp x.1.1 p.1 / ∑' q : (G.growGrammar K).Production x, sp x.1.1 q.1

/-- **The kept shares of `G` at level `n`**, rescaled: `sp_p / Σ_{q kept} sp_q` at the productions
kept `n` levels above the cap, `0` elsewhere. The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`.
-/
def growKeptShares (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => G.keptShares sp (fun _ => {p | G.IsGrowKept n p}) R p /
    G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R

/-- **The grow values** `z_n`: `z_0 = 0` and `z_{n+1}` the charged operator of `G` at the shares
kept at level `n + 1` applied to `z_n`. -/
def growValue (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞) :
    ℕ → V → ℝ≥0∞
  | 0 => 0
  | n + 1 => G.chargedPhiAtShares γ (G.growKeptShares sp (n + 1)) (growValue γ sp n)

variable {G}

/-- The grow values at a successor level. -/
theorem growValue_succ (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    (n : ℕ) : G.growValue γ sp (n + 1) =
      G.chargedPhiAtShares γ (G.growKeptShares sp (n + 1)) (G.growValue γ sp n) := rfl

/-- **The reference multisets of the grow grammar**: the copy of `p` at depth `d` references `(S, d
+ 1)` exactly `c_p(S)` times and no copy at another depth. -/
theorem growGrammar_mult_apply {K : ℕ} (x : G.GrowRule K)
    (p : (G.growGrammar K).Production x) (y : G.GrowRule K) :
    (G.growGrammar K).mult x p y = if y.1.2 = x.1.2 + 1 then G.mult x.1.1 p.1 y.1.1 else 0 := by
  simp only [Finsupp.subtypeDomain_apply]
  obtain ⟨⟨S, j⟩, _⟩ := y
  split_ifs with hj
  · simp only at hj
    subst hj
    exact Finsupp.embDomain_apply_self (depthEmbedding (x.1.2 + 1)) _ S
  · exact Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨T, hT⟩ =>
      hj (congrArg Prod.snd hT).symm

open Classical in
/-- **The production charge of a production of the grow grammar at a state `w`** is that of `G`,
with the copy's own charge, at the vector read one level down: `w` at the copy `(S, d + 1)` where it
is kept, `0` elsewhere. -/
theorem growGrammar_prodCharge {K : ℕ} (γ : ∀ x, (G.growGrammar K).Production x → ℝ≥0)
    (w : G.GrowRule K → ℝ≥0∞) (x : G.GrowRule K) (p : (G.growGrammar K).Production x) :
    (G.growGrammar K).prodCharge γ w p =
      γ x p + ∑ S ∈ (G.mult x.1.1 p.1).support, (G.mult x.1.1 p.1 S : ℝ≥0∞) *
        (if h : G.IsProductive S ∧ G.depth S + (x.1.2 + 1) ≤ K then w ⟨(S, x.1.2 + 1), h⟩
          else 0) := by
  rw [prodCharge]
  congr 1
  have key := Finsupp.sum_subtypeDomain_index (v := (G.mult x.1.1 p.1).embDomain
    (depthEmbedding (x.1.2 + 1))) (p := fun y => G.IsProductive y.1 ∧ G.depth y.1 + y.2 ≤ K)
    (fun y hy => growRule_child x p.2 (Finsupp.mem_support_iff.mp hy))
    (h := fun y n => (n : ℝ≥0∞) *
      if h : G.IsProductive y.1 ∧ G.depth y.1 + y.2 ≤ K then w ⟨y, h⟩ else 0)
  rw [Finsupp.sum_embDomain] at key
  simp only [Finsupp.sum] at key
  convert key using 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [dif_pos y.2]
  · rfl

/-- A copy of the grow grammar lies strictly above the cap. -/
theorem GrowRule.depth_lt {K : ℕ} (x : G.GrowRule K) : x.1.2 < K := by
  have := G.depth_pos x.2.1
  have := x.2.2
  omega

/-- **The least fixed point of the grow grammar is the grow value**: at the copy `(R, d)` it is
`z_{K−d}(R)`; any charge, any shares. -/
theorem chargedLfp_growGrammar (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K : ℕ} (x : G.GrowRule K) :
    (G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp) x =
      G.growValue γ sp (K - x.1.2) x.1.1 := by
  set L := (G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp)
  suffices h : ∀ n, ∀ x : G.GrowRule K, K - x.1.2 = n → L x = G.growValue γ sp n x.1.1 from
    h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.depth_lt; omega⟩
  have hpc : ∀ p : (G.growGrammar K).Production x,
      (G.growGrammar K).prodCharge (G.growCharge K γ) L p =
        G.prodCharge γ (G.growValue γ sp m) p.1 := by
    intro p
    rw [growGrammar_prodCharge, prodCharge]
    refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
    have hkept := p.2 S (Finsupp.mem_support_iff.mp hS)
    have hd := x.2.2
    have hd1 := G.depth_pos hkept.1
    rw [dif_pos ⟨hkept.1, by omega⟩, ih m (by omega) _ (by simp only; omega)]
  rw [show L x = (G.growGrammar K).chargedPhiAtShares (G.growCharge K γ) (G.growShares K sp) L x
    from congrFun (OrderHom.map_lfp _).symm x, chargedPhiAtShares_apply, growValue_succ,
    chargedPhiAtShares_apply]
  simp only [hpc, growShares, growKeptShares, keptShares_apply, shareScale_apply]
  rw [hx]
  have h1 : ∑' q : {p // G.IsGrowKept (m + 1) p}, sp x.1.1 q.1 =
      ∑' p, {p | G.IsGrowKept (m + 1) p}.indicator (sp x.1.1) p :=
    tsum_subtype {p | G.IsGrowKept (m + 1) p} (sp x.1.1)
  rw [h1]
  refine congrArg _ ((tsum_subtype {p | G.IsGrowKept (m + 1) p} fun p =>
    sp x.1.1 p / (∑' p, {p | G.IsGrowKept (m + 1) p}.indicator (sp x.1.1) p) /
      G.prodCharge γ (G.growValue γ sp m) p).trans (tsum_congr fun p => ?_))
  by_cases hp : p ∈ {p | G.IsGrowKept (m + 1) p}
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, ENNReal.zero_div,
      ENNReal.zero_div]

/-- The production charge of a production of the grow grammar at its least fixed point: at a
copy with `m + 1` levels left it is that of `G` at the grow values `z_m`. -/
theorem growGrammar_prodCharge_chargedLfp (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K m : ℕ} (x : G.GrowRule K) (hx : K - x.1.2 = m + 1)
    (p : (G.growGrammar K).Production x) :
    (G.growGrammar K).prodCharge (G.growCharge K γ)
        ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp)) p =
      G.prodCharge γ (G.growValue γ sp m) p.1 := by
  rw [growGrammar_prodCharge, prodCharge]
  refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
  have hkept := p.2 S (Finsupp.mem_support_iff.mp hS)
  have hd := x.2.2
  have hd1 := G.depth_pos hkept.1
  rw [dif_pos ⟨hkept.1, by omega⟩, chargedLfp_growGrammar]
  congr 2
  simp only
  omega

/-- The KEEP share of a production of the grow grammar at a copy with `n` levels left is the
rescaled kept share of `G` at level `n`. -/
theorem growShares_eq_growKeptShares (sp : ∀ R, G.Production R → ℝ≥0∞) {K : ℕ}
    (x : G.GrowRule K) (p : (G.growGrammar K).Production x) :
    G.growShares K sp x p = G.growKeptShares sp (K - x.1.2) x.1.1 p.1 := by
  rw [growShares, growKeptShares, keptShares_apply, shareScale_apply,
    Set.indicator_of_mem (show p.1 ∈ {p | G.IsGrowKept (K - x.1.2) p} from p.2)]
  congr 1
  simp only [keptShares_apply]
  exact tsum_subtype {p | G.IsGrowKept (K - x.1.2) p} (sp x.1.1)

/-- **The rows of the grow grammar**: at a copy `(R, d)` with `m + 1 = K − d` levels left, the
pricing output at the least fixed point gives the copy of `p` the probability
`sp'_p · z_{m+1}(R) / γ_{z_m}(p)`, `sp'` the rescaled kept shares at level `m + 1`. -/
theorem growGrammar_pricingOutput (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) {K m : ℕ} (x : G.GrowRule K) (hx : K - x.1.2 = m + 1)
    (p : (G.growGrammar K).Production x) :
    (G.growGrammar K).pricingOutput (G.growCharge K γ) (G.growShares K sp)
        ((G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp)) x p =
      G.growKeptShares sp (m + 1) x.1.1 p.1 * G.growValue γ sp (m + 1) x.1.1 /
        G.prodCharge γ (G.growValue γ sp m) p.1 := by
  rw [pricingOutput, growGrammar_prodCharge_chargedLfp γ sp x hx,
    chargedLfp_growGrammar, growShares_eq_growKeptShares]
  obtain ⟨q, -⟩ := p
  change G.growKeptShares sp (K - x.1.2) x.1.1 q * G.growValue γ sp (K - x.1.2) x.1.1 /
      G.prodCharge γ (G.growValue γ sp m) q =
    G.growKeptShares sp (m + 1) x.1.1 q * G.growValue γ sp (m + 1) x.1.1 /
      G.prodCharge γ (G.growValue γ sp m) q
  rw [hx]

end CountableSkeleton

end PricedGrammars

end
