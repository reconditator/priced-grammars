/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount


/-!
# Two ways round a cycle make the census grow exponentially

Suppose a rule carries two maps of its derivations into its derivations: both injective, both
growing a derivation by at least one and at most a fixed pad, and with no derivation in the
image of both. Iterating a word of size `k` in the two maps on a fixed derivation produces
`2^k` distinct derivations, all of size between the base plus `k` and the base plus `k` times
the pad. So the derivations of those sizes number at least `2^k`, and the census — the count of
derivations of each exact size — grows exponentially: its exponential growth rate is positive.

The passage from the cumulative count to the census is a pigeonhole and an elementary
comparison of `2^k` with a linear function of `k`, both done here, so that the grammar side has
only to build the two maps.

## Main definitions

* `DerivationDoubling.Doubling` — the two maps, with their injectivity, disjointness and size
  bounds.
* `DerivationDoubling.tower` — the derivation a word in the two maps builds from a base.

## Main results

* `DerivationDoubling.tower_injective_of_length` — words of a common length build distinct
  derivations.
* `DerivationDoubling.two_pow_le_sum_exactCount_lift` — carried to another rule by an injective map
  that never lowers the size and adds a bounded number of nodes, the derivations of the sizes the
  tower reaches number at least `2^k`.
* `DerivationDoubling.zero_lt_expGrowthSup_exactCount` — **the growth**: a doubling pair at a rule
  with a derivation, carried in that way to a second rule, makes the exponential growth rate of the
  census positive.

## Modeling decisions

* **Disjointness is asked of the two maps globally.** Every construction the grammar side
  offers differs at a reference of the applied production, so no threshold on the size of the
  argument is needed and the tower is a plain iteration.
* **The sizes are bracketed, not fixed.** The two maps may pay different pads, so the tower
  produces derivations of many sizes; the statement collects them in an interval, and the
  pigeonhole picks out one size that carries an exponential share.
* **The comparison of `2^k` with a linear function is done at a sparse set of `k`.** The growth
  rate is an upper limit, so only infinitely many sizes need the estimate; taking `k` a
  multiple of four makes `2^k` a square and the comparison elementary.

## Scope

* Only positivity of the growth rate is proved. No value is computed, and no lower bound on the
  rate in terms of the pad is claimed, though the proof produces one.
* The doubling pair is a hypothesis here. Nothing in this file builds one from the shape of a
  grammar.

## Tags

skeleton, complete derivation, census, exponential growth, doubling, pigeonhole
-/

@[expose] public section

open scoped BigOperators ENNReal

open Filter ExpGrowth

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationDoubling

open DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A **doubling pair** at a rule: two injective maps of its derivations into its derivations,
with disjoint images, each growing a derivation by at least one node and at most a fixed
pad. -/
structure Doubling (G : Skeleton V) (T : V) where
  /-- The two maps. -/
  toFun : Bool → G.Derivation T → G.Derivation T
  /-- A bound on the number of nodes either map adds. -/
  pad : ℕ
  /-- Each map is injective. -/
  injective : ∀ b, Function.Injective (toFun b)
  /-- The images of the two maps are disjoint. -/
  ne : ∀ w w' : G.Derivation T, toFun false w ≠ toFun true w'
  /-- Each map grows a derivation. -/
  lt_nodeCount : ∀ b w, nodeCount w < nodeCount (toFun b w)
  /-- Each map grows a derivation by at most the pad. -/
  nodeCount_le : ∀ b w, nodeCount (toFun b w) ≤ nodeCount w + pad

namespace Doubling

variable {T : V}

/-- The pad of a doubling pair at a rule with a derivation is at least one. -/
theorem one_le_pad (D : Doubling G T) (w : G.Derivation T) : 1 ≤ D.pad := by
  have h₁ := D.lt_nodeCount false w
  have h₂ := D.nodeCount_le false w
  omega

end Doubling

/-- The derivation a word in the two maps builds from a base derivation. -/
def tower {T : V} (D : Doubling G T) (τ₀ : G.Derivation T) : List Bool → G.Derivation T
  | [] => τ₀
  | b :: l => D.toFun b (tower D τ₀ l)

/-- The tower grows by at most the pad at each letter. -/
theorem nodeCount_tower_le {T : V} (D : Doubling G T) (τ₀ : G.Derivation T) :
    ∀ l : List Bool, nodeCount (tower D τ₀ l) ≤ nodeCount τ₀ + l.length * D.pad
  | [] => by simp [tower]
  | b :: l => by
      have h := D.nodeCount_le b (tower D τ₀ l)
      have := nodeCount_tower_le D τ₀ l
      simp only [tower, List.length_cons]
      have hmul : (l.length + 1) * D.pad = l.length * D.pad + D.pad := by ring
      omega

/-- The tower grows by at least one node at each letter. -/
theorem le_nodeCount_tower {T : V} (D : Doubling G T) (τ₀ : G.Derivation T) :
    ∀ l : List Bool, nodeCount τ₀ + l.length ≤ nodeCount (tower D τ₀ l)
  | [] => by simp [tower]
  | b :: l => by
      have h := D.lt_nodeCount b (tower D τ₀ l)
      have := le_nodeCount_tower D τ₀ l
      simp only [tower, List.length_cons]
      omega

/-- **Words of a common length build distinct derivations.** -/
theorem tower_injective_of_length {T : V} (D : Doubling G T) (τ₀ : G.Derivation T) :
    ∀ l l' : List Bool, l.length = l'.length → tower D τ₀ l = tower D τ₀ l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hlen, heq => by
      simp only [tower] at heq
      have hb : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd heq (D.ne _ _)
        · exact absurd heq.symm (D.ne _ _)
        · rfl
      subst hb
      have htail := D.injective b heq
      have hlen' : l.length = l'.length := by simpa using hlen
      rw [tower_injective_of_length D τ₀ l l' hlen' htail]

/-- **The tower is exponentially large, read at a rule that reaches the doubling.** An injective map
that never lowers the size and adds at most `M'` to it, from the derivations of the rule carrying
the doubling pair to the derivations of the start, carries the tower there, so the derivations of
the start of the sizes the carried tower reaches number at least `2^k`. -/
theorem two_pow_le_sum_exactCount_lift {T R : V} (D : Doubling G T) (τ₀ : G.Derivation T)
    {M' : ℕ} (f : G.Derivation T → G.Derivation R) (hf : Function.Injective f)
    (hge : ∀ w, nodeCount w ≤ nodeCount (f w))
    (hle : ∀ w, nodeCount (f w) ≤ nodeCount w + M') (k : ℕ) :
    2 ^ k ≤ ∑ m ∈ Finset.Icc k (nodeCount τ₀ + M' + k * D.pad), exactCount G R m := by
  classical
  have hmem : ∀ b : Fin k → Bool, nodeCount (f (tower D τ₀ (List.ofFn b)))
      ∈ Finset.Icc k (nodeCount τ₀ + M' + k * D.pad) := by
    intro b
    have h₁ := le_nodeCount_tower D τ₀ (List.ofFn b)
    have h₂ := nodeCount_tower_le D τ₀ (List.ofFn b)
    rw [List.length_ofFn] at h₁ h₂
    have h₃ := hge (tower D τ₀ (List.ofFn b))
    have h₄ := hle (tower D τ₀ (List.ofFn b))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Function.Injective
      (fun b : Fin k → Bool => (⟨f (tower D τ₀ (List.ofFn b)), hmem b⟩ :
        {τ : G.Derivation R // nodeCount τ ∈
          Finset.Icc k (nodeCount τ₀ + M' + k * D.pad)})) := by
    intro a b hab
    have h : f (tower D τ₀ (List.ofFn a)) = f (tower D τ₀ (List.ofFn b)) := congrArg Subtype.val hab
    have hlen : (List.ofFn a).length = (List.ofFn b).length := by simp
    exact List.ofFn_injective (tower_injective_of_length D τ₀ _ _ hlen (hf h))
  calc (2 : ℕ) ^ k = Nat.card (Fin k → Bool) := by
        simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card {τ : G.Derivation R // nodeCount τ ∈
          Finset.Icc k (nodeCount τ₀ + M' + k * D.pad)} :=
        Nat.card_le_card_of_injective _ hinj
    _ ≤ ∑ m ∈ Finset.Icc k (nodeCount τ₀ + M' + k * D.pad), exactCount G R m :=
        card_le_sum_exactCount G R _

/-! ### From doubling to a positive growth rate -/

/-- **Exponentially many derivations of linearly many sizes make the census grow
exponentially.** -/
theorem zero_lt_expGrowthSup_of_two_pow_le {R : V} {n₀ M : ℕ} (hM : 1 ≤ M)
    (h : ∀ k : ℕ, 2 ^ k ≤ ∑ m ∈ Finset.Icc k (n₀ + k * M), exactCount G R m) :
    0 < expGrowthSup (fun n => (exactCount G R n : ℝ≥0∞)) := by
  classical
  set a : ℝ := Real.log 2 / (2 * (1 + M)) with ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hapos : 0 < a := by
    rw [ha]
    positivity
  have hfreq : ∃ᶠ m : ℕ in atTop,
      (a : EReal) ≤ ENNReal.log (exactCount G R m : ℝ≥0∞) / (m : EReal) := by
    rw [Filter.frequently_atTop]
    intro K₀
    set i := max K₀ (n₀ + 4 * M + 1) with hi
    have hiK : K₀ ≤ i := le_max_left _ _
    have hibig : n₀ + 4 * M + 1 ≤ i := le_max_right _ _
    have hi1 : 0 < i := by omega
    set k := 4 * i with hk
    set N := n₀ + k * M with hN
    have hne : (Finset.Icc k N).Nonempty := by
      refine Finset.nonempty_Icc.mpr ?_
      have : k * 1 ≤ k * M := Nat.mul_le_mul_left k hM
      omega
    obtain ⟨m, hmmem, hmmax⟩ := Finset.exists_max_image (Finset.Icc k N) (exactCount G R) hne
    have hcard : (Finset.Icc k N).card ≤ N + 1 := by
      rw [Nat.card_Icc]
      omega
    have hbound : (2 : ℕ) ^ k ≤ (N + 1) * exactCount G R m := by
      refine le_trans (h k) (le_trans (Finset.sum_le_card_nsmul _ _ _ hmmax) ?_)
      simpa [smul_eq_mul] using Nat.mul_le_mul_right (exactCount G R m) hcard
    have hsquare : N + 1 ≤ 2 ^ (2 * i) := by
      have h1 : n₀ ≤ n₀ * i := Nat.le_mul_of_pos_right _ hi1
      have h2 : k * M = 4 * M * i := by rw [hk]; ring
      have hii : N + 1 ≤ i * i := by
        calc N + 1 = n₀ + k * M + 1 := by rw [hN]
          _ ≤ n₀ * i + 4 * M * i + i := Nat.add_le_add (Nat.add_le_add h1 (le_of_eq h2)) hi1
          _ = (n₀ + 4 * M + 1) * i := by ring
          _ ≤ i * i := Nat.mul_le_mul_right i hibig
      have h3 : i < 2 ^ i := Nat.lt_two_pow_self
      calc N + 1 ≤ i * i := hii
        _ ≤ 2 ^ i * 2 ^ i := Nat.mul_le_mul (le_of_lt h3) (le_of_lt h3)
        _ = 2 ^ (2 * i) := by rw [← pow_add, two_mul]
    have hpos2 : 0 < (2 : ℕ) ^ (2 * i) := pow_pos (by norm_num) _
    have hlarge : (2 : ℕ) ^ (2 * i) ≤ exactCount G R m := by
      have hk4 : (2 : ℕ) ^ k = 2 ^ (2 * i) * 2 ^ (2 * i) := by
        rw [← pow_add, hk]
        congr 1
        omega
      refine Nat.le_of_mul_le_mul_left ?_ hpos2
      exact le_trans (le_of_eq hk4.symm) (le_trans hbound (Nat.mul_le_mul_right _ hsquare))
    obtain ⟨hmk, hmN⟩ := Finset.mem_Icc.mp hmmem
    refine ⟨m, le_trans hiK (by omega), ?_⟩
    have hcpos : 0 < exactCount G R m := lt_of_lt_of_le hpos2 hlarge
    have hmpos : 0 < m := by omega
    have hlogc : (2 * i : ℝ) * Real.log 2 ≤ Real.log (exactCount G R m) := by
      have hcast : ((2 : ℝ) ^ (2 * i)) ≤ (exactCount G R m : ℝ) := by exact_mod_cast hlarge
      calc (2 * i : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * i)) := by
            rw [Real.log_pow]
            push_cast
            ring
        _ ≤ Real.log (exactCount G R m) := Real.log_le_log (by positivity) hcast
    have hle : a * m ≤ (2 * i : ℝ) * Real.log 2 := by
      have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hNk : (N : ℝ) ≤ (k : ℝ) * (1 + M) := by
        have hnat : N ≤ k * (1 + M) := by
          have hn₀k : n₀ ≤ k := by omega
          calc N = n₀ + k * M := hN
            _ ≤ k + k * M := by omega
            _ = k * (1 + M) := by ring
        exact_mod_cast hnat
      have hk' : (k : ℝ) = 4 * (i : ℝ) := by
        rw [hk]
        push_cast
        ring
      calc a * m ≤ a * ((k : ℝ) * (1 + M)) :=
            mul_le_mul_of_nonneg_left (le_trans hmN' hNk) (le_of_lt hapos)
        _ = (2 * i : ℝ) * Real.log 2 := by
            rw [ha, hk']
            have hne' : (1 : ℝ) + (M : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have hcast : ENNReal.log (exactCount G R m : ℝ≥0∞) / (m : EReal)
        = ((Real.log (exactCount G R m) / m : ℝ) : EReal) := by
      have hne0 : ((exactCount G R m : ℝ≥0∞)) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]
        omega
      have hnetop : ((exactCount G R m : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.log_pos_real hne0 hnetop, ENNReal.toReal_natCast, EReal.coe_div]
      rfl
    rw [hcast]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [le_div_iff₀ (by exact_mod_cast hmpos)]
    exact le_trans hle hlogc
  rw [expGrowthSup]
  refine lt_of_lt_of_le ?_ (Filter.le_limsup_of_frequently_le hfreq)
  exact_mod_cast hapos

/-- **A doubling pair below a rule makes that rule's census grow exponentially.** Here "below" means
that the rule of the pair has a derivation, and that an injective map carries its derivations to
derivations of the other rule, never lowering the size and adding at most a fixed number of nodes.
-/
theorem zero_lt_expGrowthSup_exactCount {T R : V} (D : Doubling G T) (τ₀ : G.Derivation T)
    {M' : ℕ} (f : G.Derivation T → G.Derivation R) (hf : Function.Injective f)
    (hge : ∀ w, nodeCount w ≤ nodeCount (f w))
    (hle : ∀ w, nodeCount (f w) ≤ nodeCount w + M') :
    0 < expGrowthSup (fun n => (exactCount G R n : ℝ≥0∞)) :=
  zero_lt_expGrowthSup_of_two_pow_le (D.one_le_pad τ₀)
    (two_pow_le_sum_exactCount_lift D τ₀ f hf hge hle)

end DerivationDoubling

end PricedGrammars
