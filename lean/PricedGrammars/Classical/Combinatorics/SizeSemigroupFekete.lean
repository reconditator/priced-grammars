/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.FrobeniusNumber


/-!
# Fekete's lemma on a size semigroup

Fekete's lemma says that a subadditive sequence `u (m + n) ≤ u m + u n` has
`u n / n` convergent. Mathlib carries it (`Subadditive.tendsto_lim`) in the form
that is standard and, for a census (the sequence `c n` counting, or weighing, the objects
of a class by their size `n`), unusable: it asks for the inequality at **every** pair
`m, n : ℕ`, and it concludes along **every** `n : ℕ`.

A census of trees closed under grafting is not like that. The sizes it can realise form a
sub-semigroup `S ⊆ ℕ` — closed under addition because two trees graft into one, but in general
a proper subset, and possibly a proper sublattice: a census can be supported on the even sizes
alone. Off `S` the census is zero and its logarithm is not a real number, so neither the
hypothesis nor the conclusion of the mathlib lemma can even be stated there.

This file proves the semigroup-restricted form. The sequence is superadditive
(mathlib has no `Superadditive`), the hypothesis is asked for only on `S`, and
the conclusion is asserted only along `S`:

    `∀ ε > 0, ∃ N, ∀ s ∈ S, N ≤ s → |h s - 𝓕 · s| ≤ ε · s`

with `𝓕 = feketeLim h S` the supremum of the slopes `h s / s` along `S`. The
statement is two-sided at the `o(n)` grade and carries **no** rate: that is the
point, and it is why nothing here needs a coefficient-transfer estimate.

## Main definitions

* `AddClosed`, `SuperadditiveOn`, `slopes`, `feketeLim` — the setting and the
  limit: a set of naturals closed under addition, superadditivity along it, the
  slopes `h s / s`, and their supremum.
* `ShiftedSupermul`, `shiftSet`, `logShift` — the census bridge: the shifted
  supermultiplicativity a grafting argument supplies, the translated size set,
  and the sequence the Fekete engine runs on.

## Main results

* `AddClosed.mem_of_mem_closure` — closure membership plus nonzero gives membership.
* `mul_add_mem`, `mul_add_le_of_superadditiveOn` — the iterated grafting estimate.
* `le_feketeLim_mul` — the upper half, exact and with no error term at all.
* `exists_forall_sub_le` — the lower half, the semigroup-restricted Fekete estimate.
* `exists_forall_abs_sub_le` — the two-sided `o(n)` statement along `S`.
* `feketeLim_le` — the limit is under any affine upper bound's slope.
* `affine_ub_shiftSet`, `feketeLim_logShift_le` — the same, in census form.
* `exists_forall_abs_log_sub_le` — the `o(n)` statement in census form,
  along `A`.

## Modeling decisions

* **Sequences only.** The engine runs on a real sequence `h` and a set `S` of naturals
  closed under addition (`AddClosed`); the census form runs on a real sequence `c` and a size set
  `A`. A caller supplies the census and the facts packaged in `ShiftedSupermul`.
* **Standing hypotheses.** Superadditivity along `S` (`SuperadditiveOn`), an affine upper bound
  `h s ≤ M·s + B` on `S`, and one nonzero element of `S`. The census form asks instead for a
  positive connecting factor, positivity of the census on `A`, closure of `A` under grafting
  through the connecting size, the shifted supermultiplicative inequality, an affine upper
  bound on `log c`, and one positive element of `A`.
* **The limit is named, not assumed.** `feketeLim` is the supremum of the slopes `h s / s` over
  the nonzero elements of `S`; every statement is made along `S` only.

## Scope

The estimates hold along the size set only; off it nothing is asserted. They are `o(n)` and
carry no rate. The limit is shown to be at most the slope of any affine upper bound, but no
lower bound identifying it with a quantity computed elsewhere is proved here. Nothing here
produces a `ShiftedSupermul` package: the connecting tree and the positivity of the census are the
caller's hypotheses.

## Implementation notes

### Why the restriction is not free

The classical proof divides `n` by a near-optimal `n₀` and controls the
remainder. On a semigroup the remainder must itself lie in `S`, and there is no
reason for it to. The input that repairs this is the numerical-semigroup theorem
`Nat.exists_mem_closure_of_ge`: every sufficiently large multiple of
`Nat.setGcd S` lies in the additive closure of `S`. So the remainder can be
*chosen* in a window of size `s₀` above a threshold, and every element of that
window that is a multiple of the gcd is available. `AddClosed.mem_of_mem_closure` then
turns closure membership back into membership of `S` itself, using only that `S`
is closed under addition.

The remaining estimate is exact rather than asymptotic. Writing `s = s₀·q + r`
with `r` in the window,

    `q · h s₀ = s · (h s₀ / s₀) - r · (h s₀ / s₀)`,

and the second term is bounded by the *constant* `W·|h s₀|/s₀` because `r < W`.
So a single constant absorbs the remainder, uniformly in `s`, and no case split
on the sign of `h s₀` is needed.

### The census bridge

`ShiftedSupermul` packages what a grafting argument actually supplies: not
`c (m + n) ≥ c m · c n` but `c (m + n + k₀) ≥ w₀ · c m · c n`, where `k₀` is the
size of a fixed connecting tree and `w₀` its factor. Translating the
size set by `k₀` turns the shifted inequality into an unshifted one on
`shiftSet A k₀`, which is where the Fekete engine runs; `logShift` is the
sequence it runs on.

## References

* M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
  ganzzahligen Koeffizienten*, Math. Z. 17 (1923)

## Tags

Fekete's lemma, superadditive, numerical semigroup, census, exponential growth rate
-/

@[expose] public section

namespace Fekete

open scoped Nat

/-- A set of naturals closed under addition: the shape a set of realisable
tree sizes has when trees graft. -/
def AddClosed (S : Set ℕ) : Prop :=
  ∀ ⦃s⦄, s ∈ S → ∀ ⦃t⦄, t ∈ S → s + t ∈ S

/-- `h` is superadditive along `S`. The inequality is asked for only at pairs
drawn from `S`; off `S` the value of `h` is unconstrained. -/
def SuperadditiveOn (h : ℕ → ℝ) (S : Set ℕ) : Prop :=
  ∀ ⦃s⦄, s ∈ S → ∀ ⦃t⦄, t ∈ S → h s + h t ≤ h (s + t)

/-- The slopes of `h` along the nonzero elements of `S`. -/
def slopes (h : ℕ → ℝ) (S : Set ℕ) : Set ℝ :=
  (fun s : ℕ => h s / (s : ℝ)) '' (S \ {0})

/-- The Fekete limit of `h` along `S`: the supremum of the slopes. For `S` closed under addition and
`h` superadditive and bounded above by an affine function along `S` this is the common value of the
two-sided `o(n)` estimate. JUNK VALUE: `0` when the slopes are unbounded above, and when there are
none. -/
noncomputable def feketeLim (h : ℕ → ℝ) (S : Set ℕ) : ℝ :=
  sSup (slopes h S)

variable {S : Set ℕ} {h : ℕ → ℝ}

/-- The slope `h s / s` at a nonzero `s ∈ S` is one of the slopes. -/
theorem mem_slopes {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    h s / (s : ℝ) ∈ slopes h S :=
  ⟨s, ⟨hs, hs0⟩, rfl⟩

/-- A nonzero element of `S` makes the slope set nonempty. -/
theorem slopes_nonempty {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    (slopes h S).Nonempty :=
  ⟨_, mem_slopes hs hs0⟩

/-- An affine upper bound along `S` bounds the slopes. -/
theorem bddAbove_slopes {M B : ℝ} (hub : ∀ s ∈ S, h s ≤ M * s + B) :
    BddAbove (slopes h S) := by
  refine ⟨M + |B|, ?_⟩
  rintro x ⟨s, ⟨hs, hs0⟩, rfl⟩
  have hs0' : s ≠ 0 := hs0
  have hspos : (0 : ℝ) < s := by
    exact_mod_cast Nat.pos_of_ne_zero hs0'
  rw [div_le_iff₀ hspos]
  have hone : (1 : ℝ) ≤ s := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0'
  calc h s ≤ M * s + B := hub s hs
    _ ≤ M * s + |B| * s := by
        have : B ≤ |B| * s := le_trans (le_abs_self B) (le_mul_of_one_le_right (abs_nonneg B) hone)
        linarith
    _ = (M + |B|) * s := by ring

/-- Under an affine upper bound, every slope is at most the Fekete limit. -/
theorem div_le_feketeLim {M B : ℝ} (hub : ∀ s ∈ S, h s ≤ M * s + B)
    {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    h s / (s : ℝ) ≤ feketeLim h S :=
  le_csSup (bddAbove_slopes hub) (mem_slopes hs hs0)

/-- The upper half of the two-sided statement, and it is exact: under an affine upper bound
`h s ≤ M·s + B` on `S`, at a nonzero `s ∈ S` the value `h s` is at most the Fekete limit times `s`,
with no error term. -/
theorem le_feketeLim_mul {M B : ℝ} (hub : ∀ s ∈ S, h s ≤ M * s + B)
    {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    h s ≤ feketeLim h S * (s : ℝ) := by
  have hspos : (0 : ℝ) < s := by
    exact_mod_cast Nat.pos_of_ne_zero hs0
  have := div_le_feketeLim hub hs hs0
  rw [div_le_iff₀ hspos] at this
  linarith

/-- A set closed under addition contains every nonzero element of its additive
closure. -/
theorem AddClosed.mem_of_mem_closure (hS : AddClosed S) {m : ℕ}
    (hm : m ∈ AddSubmonoid.closure S) (hm0 : m ≠ 0) : m ∈ S := by
  have hle : AddSubmonoid.closure S ≤
      { carrier := insert 0 S
        add_mem' := by
          rintro a b (rfl | ha) (rfl | hb)
          · exact Or.inl rfl
          · exact Or.inr (by simpa using hb)
          · exact Or.inr (by simpa using ha)
          · exact Or.inr (hS ha hb)
        zero_mem' := Or.inl rfl } :=
    AddSubmonoid.closure_le.mpr fun x hx => Or.inr hx
  rcases hle hm with rfl | h
  · exact absurd rfl hm0
  · exact h

/-- Grafting `q` copies of `s₀` onto `r` stays inside `S`. Here `S` is closed under addition and
`s₀` and `r` lie in `S`. -/
theorem mul_add_mem (hS : AddClosed S) {s₀ r : ℕ} (hs₀ : s₀ ∈ S) (hr : r ∈ S) :
    ∀ q : ℕ, s₀ * q + r ∈ S := by
  intro q
  induction q with
  | zero => simpa using hr
  | succ q ih =>
      have : s₀ * (q + 1) + r = s₀ + (s₀ * q + r) := by ring
      rw [this]
      exact hS hs₀ ih

/-- The iterated superadditivity estimate: `q` graftings of `s₀` onto `r`. Here `S` is closed under
addition, `h` is superadditive along `S`, and `s₀` and `r` lie in `S`. -/
theorem mul_add_le_of_superadditiveOn (hS : AddClosed S) (hsuper : SuperadditiveOn h S)
    {s₀ r : ℕ} (hs₀ : s₀ ∈ S) (hr : r ∈ S) :
    ∀ q : ℕ, (q : ℝ) * h s₀ + h r ≤ h (s₀ * q + r) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      have hidx : s₀ * (q + 1) + r = s₀ + (s₀ * q + r) := by ring
      have hmem : s₀ * q + r ∈ S := mul_add_mem hS hs₀ hr q
      have hstep : h s₀ + h (s₀ * q + r) ≤ h (s₀ + (s₀ * q + r)) := hsuper hs₀ hmem
      rw [hidx]
      have : ((q : ℝ) + 1) * h s₀ + h r = h s₀ + ((q : ℝ) * h s₀ + h r) := by ring
      push_cast
      rw [this]
      linarith

/-- A lower bound for `h` on any initial window. -/
theorem exists_window_lower_bound (h : ℕ → ℝ) (W : ℕ) :
    ∃ K : ℝ, ∀ r < W, K ≤ h r := by
  classical
  rcases (Finset.range W).eq_empty_or_nonempty with hE | hne
  · exact ⟨0, fun r hr => absurd (Finset.mem_range.mpr hr) (by simp [hE])⟩
  · exact ⟨(Finset.range W).inf' hne h, fun r hr =>
      Finset.inf'_le _ (Finset.mem_range.mpr hr)⟩

/-- **The semigroup-restricted Fekete estimate.** Along `S`, and only along `S`,
the sequence is eventually within `ε·s` of its Fekete slope from below.

The numerical-semigroup input `Nat.exists_mem_closure_of_ge` is what makes the remainder of the
division available: it lies in a bounded window and is a multiple of `Nat.setGcd S`, hence lies in
`S`. Here `S` is closed under addition and has a nonzero element, `h` is superadditive along `S`,
and `ε > 0`. -/
theorem exists_forall_sub_le (hS : AddClosed S) (hsuper : SuperadditiveOn h S)
    {s₁ : ℕ} (hs₁ : s₁ ∈ S) (hs₁0 : s₁ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s ∈ S, N ≤ s → feketeLim h S * (s : ℝ) - ε * s ≤ h s := by
  classical
  have hne : (slopes h S).Nonempty := slopes_nonempty hs₁ hs₁0
  obtain ⟨x, hx, hxgt⟩ :=
    exists_lt_of_lt_csSup hne (show feketeLim h S - ε / 2 < feketeLim h S by linarith)
  obtain ⟨s₀, ⟨hs₀S, hs₀0⟩, rfl⟩ := hx
  have hs₀ne : s₀ ≠ 0 := hs₀0
  have hs₀pos : 0 < s₀ := Nat.pos_of_ne_zero hs₀ne
  have hs₀posR : (0 : ℝ) < s₀ := by exact_mod_cast hs₀pos
  obtain ⟨n₀, hn₀⟩ := Nat.exists_mem_closure_of_ge S
  set n₁ : ℕ := n₀ + 1 with hn₁def
  set W : ℕ := n₁ + s₀ with hWdef
  obtain ⟨K, hK⟩ := exists_window_lower_bound h W
  set C₁ : ℝ := (W : ℝ) * |h s₀| / s₀ with hC₁def
  refine ⟨max W ⌈(C₁ - K) / (ε / 2)⌉₊, ?_⟩
  intro s hsS hsN
  have hWs : W ≤ s := le_trans (le_max_left _ _) hsN
  have hceil : ⌈(C₁ - K) / (ε / 2)⌉₊ ≤ s := le_trans (le_max_right _ _) hsN
  have hn₁s : n₁ ≤ s := by omega
  -- divide `s - n₁` by `s₀` and put the remainder in the window `[n₁, W)`
  set m : ℕ := (s - n₁) % s₀ with hmdef
  set q : ℕ := (s - n₁) / s₀ with hqdef
  set r : ℕ := n₁ + m with hrdef
  have hdivmod : s₀ * q + m = s - n₁ := Nat.div_add_mod (s - n₁) s₀
  have hmlt : m < s₀ := Nat.mod_lt _ hs₀pos
  have hrW : r < W := by omega
  have hkey : s₀ * q + r = s := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = s₀ * q := ⟨_, rfl⟩
    rw [← ht] at hdivmod ⊢
    omega
  -- the remainder lies in `S`
  have hgcd_s : Nat.setGcd S ∣ s := Nat.setGcd_dvd_of_mem hsS
  have hgcd_s₀ : Nat.setGcd S ∣ s₀ := Nat.setGcd_dvd_of_mem hs₀S
  have hgcd_r : Nat.setGcd S ∣ r := by
    have hsub : s - s₀ * q = r := by omega
    have : Nat.setGcd S ∣ s - s₀ * q :=
      Nat.dvd_sub hgcd_s (Dvd.dvd.mul_right hgcd_s₀ q)
    rwa [hsub] at this
  have hrn₀ : n₀ ≤ r := by omega
  have hrS : r ∈ S :=
    hS.mem_of_mem_closure (hn₀ r hrn₀ hgcd_r) (by omega)
  -- the grafting estimate
  have hgraft : (q : ℝ) * h s₀ + h r ≤ h s := by
    have := mul_add_le_of_superadditiveOn hS hsuper hs₀S hrS q
    rwa [hkey] at this
  -- exact bookkeeping for the remainder
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hqR : (q : ℝ) * s₀ = (s : ℝ) - r := by
    have hc : ((s₀ * q + r : ℕ) : ℝ) = ((s : ℕ) : ℝ) := by rw [hkey]
    push_cast at hc
    linarith
  have hrem : (r : ℝ) * (h s₀ / s₀) ≤ C₁ := by
    have hrle : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast hrW.le
    have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    calc (r : ℝ) * (h s₀ / s₀) ≤ |(r : ℝ) * (h s₀ / s₀)| := le_abs_self _
      _ = (r : ℝ) * (|h s₀| / s₀) := by
          rw [abs_mul, abs_of_nonneg hrnn, abs_div, abs_of_pos hs₀posR]
      _ ≤ (W : ℝ) * (|h s₀| / s₀) := by
          exact mul_le_mul_of_nonneg_right hrle (by positivity)
      _ = C₁ := by rw [hC₁def]; ring
  have hqest : (s : ℝ) * (h s₀ / s₀) - C₁ ≤ (q : ℝ) * h s₀ := by
    have hsplit : (q : ℝ) * h s₀ = (s : ℝ) * (h s₀ / s₀) - (r : ℝ) * (h s₀ / s₀) := by
      have hcollect : (s : ℝ) * (h s₀ / s₀) - (r : ℝ) * (h s₀ / s₀)
          = ((q : ℝ) * s₀) * (h s₀ / s₀) := by rw [hqR]; ring
      rw [hcollect]
      field_simp
    rw [hsplit]
    linarith
  -- the window bound and the threshold
  have hKr : K ≤ h r := hK r hrW
  have hthresh : C₁ - K ≤ ε / 2 * s := by
    have h2 : (0 : ℝ) < ε / 2 := by linarith
    have : (C₁ - K) / (ε / 2) ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ h2] at this
    linarith
  have hslope : feketeLim h S - ε / 2 ≤ h s₀ / s₀ := le_of_lt hxgt
  have hmain : (s : ℝ) * (feketeLim h S - ε / 2) ≤ (s : ℝ) * (h s₀ / s₀) :=
    mul_le_mul_of_nonneg_left hslope hsR
  nlinarith [hgraft, hqest, hKr, hthresh, hmain]

/-- **The two-sided `o(n)` statement along a size semigroup.** No rate is claimed. Here `S` is
closed under addition and has a nonzero element, `h` is superadditive along `S`, `h s ≤ M·s + B` on
`S`, and `ε > 0`. -/
theorem exists_forall_abs_sub_le {M B : ℝ} (hS : AddClosed S)
    (hsuper : SuperadditiveOn h S) (hub : ∀ s ∈ S, h s ≤ M * s + B)
    {s₁ : ℕ} (hs₁ : s₁ ∈ S) (hs₁0 : s₁ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s ∈ S, N ≤ s → |h s - feketeLim h S * (s : ℝ)| ≤ ε * s := by
  obtain ⟨N, hN⟩ := exists_forall_sub_le hS hsuper hs₁ hs₁0 hε
  refine ⟨max N 1, fun s hsS hsN => ?_⟩
  have hs0 : s ≠ 0 := by
    have : 1 ≤ s := le_trans (le_max_right _ _) hsN
    omega
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hupper : h s ≤ feketeLim h S * (s : ℝ) := le_feketeLim_mul hub hsS hs0
  have hlower := hN s hsS (le_trans (le_max_left _ _) hsN)
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg hε.le hsR]

/-- The Fekete limit is at most the slope of any affine upper bound on `h` along `S`. Here `S` is
closed under addition and has a nonzero element, and `h` is superadditive along `S`. -/
theorem feketeLim_le {M B : ℝ} (hS : AddClosed S) (hsuper : SuperadditiveOn h S)
    (hub : ∀ s ∈ S, h s ≤ M * s + B)
    {s₁ : ℕ} (hs₁ : s₁ ∈ S) (hs₁0 : s₁ ≠ 0) :
    feketeLim h S ≤ M := by
  by_contra hcon
  rw [not_le] at hcon
  set ε : ℝ := (feketeLim h S - M) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨N, hN⟩ := exists_forall_sub_le hS hsuper hs₁ hs₁0 hε
  -- multiples of `s₁` are in `S` and are unbounded
  have hmul : ∀ q : ℕ, s₁ * (q + 1) ∈ S := by
    intro q
    have hstep := mul_add_mem hS hs₁ hs₁ q
    have hidx : s₁ * (q + 1) = s₁ * q + s₁ := by ring
    rw [hidx]
    exact hstep
  have hs₁pos : 0 < s₁ := Nat.pos_of_ne_zero hs₁0
  obtain ⟨q, hq⟩ : ∃ q : ℕ, max N ⌈(|B| + 1) / ε⌉₊ ≤ s₁ * (q + 1) := by
    refine ⟨max N ⌈(|B| + 1) / ε⌉₊, ?_⟩
    calc max N ⌈(|B| + 1) / ε⌉₊ ≤ max N ⌈(|B| + 1) / ε⌉₊ + 1 := Nat.le_succ _
      _ ≤ s₁ * (max N ⌈(|B| + 1) / ε⌉₊ + 1) := Nat.le_mul_of_pos_left _ hs₁pos
  set s : ℕ := s₁ * (q + 1) with hsdef
  have hsS : s ∈ S := hmul q
  have hlow := hN s hsS (le_trans (le_max_left _ _) hq)
  have hupp := hub s hsS
  have hbig : ⌈(|B| + 1) / ε⌉₊ ≤ s := le_trans (le_max_right _ _) hq
  have hsbound : (|B| + 1) / ε ≤ (s : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hbig)
  rw [div_le_iff₀ hε] at hsbound
  have hB : B ≤ |B| := le_abs_self B
  -- `(𝓕 - M - ε)·s ≤ B` forces `s` bounded
  nlinarith [hlow, hupp, hsbound, hB]

/-! ### The census bridge -/

/-- What a grafting argument supplies for a census: not supermultiplicativity
but **shifted** supermultiplicativity, through a fixed connecting tree of
size `k₀` and factor `w₀`. -/
structure ShiftedSupermul (c : ℕ → ℝ) (A : Set ℕ) (k₀ : ℕ) (w₀ : ℝ) : Prop where
  /-- the connecting factor is positive -/
  w_pos : 0 < w₀
  /-- the census is positive on the size support -/
  pos : ∀ n ∈ A, 0 < c n
  /-- grafting keeps the size in the support -/
  mem : ∀ m ∈ A, ∀ n ∈ A, m + n + k₀ ∈ A
  /-- the census at the size of the graft is at least the connecting factor times the product of the
two censuses -/
  le : ∀ m ∈ A, ∀ n ∈ A, w₀ * (c m * c n) ≤ c (m + n + k₀)

/-- The size support translated by the connecting size. This is the set the
Fekete engine runs on: translating turns the shifted inequality into a genuine
superadditivity. -/
def shiftSet (A : Set ℕ) (k₀ : ℕ) : Set ℕ := (· + k₀) '' A

/-- The sequence the Fekete engine runs on: the log-census read on the
translated support, offset by the connecting factor. JUNK VALUE: the first term is `0` where the
census is `0`. -/
noncomputable def logShift (c : ℕ → ℝ) (k₀ : ℕ) (w₀ : ℝ) (s : ℕ) : ℝ :=
  Real.log (c (s - k₀)) + Real.log w₀

variable {c : ℕ → ℝ} {A : Set ℕ} {k₀ : ℕ} {w₀ : ℝ}

/-- Translating a size by the connecting size `k₀` lands in `shiftSet A k₀`. -/
theorem mem_shiftSet {n : ℕ} (hn : n ∈ A) : n + k₀ ∈ shiftSet A k₀ := ⟨n, hn, rfl⟩

/-- `logShift` read on a translated size is the log-census plus the logarithm of the connecting
factor. -/
theorem logShift_add_k₀ (c : ℕ → ℝ) (k₀ : ℕ) (w₀ : ℝ) (n : ℕ) :
    logShift c k₀ w₀ (n + k₀) = Real.log (c n) + Real.log w₀ := by
  simp [logShift]

/-- The translated size set is closed under addition, by grafting. Here the census `c` is positive
on `A`, `A` is closed under grafting through the connecting size `k₀`, and `c` is shifted
supermultiplicative there with a positive factor `w₀`. -/
theorem ShiftedSupermul.addClosed_shiftSet (H : ShiftedSupermul c A k₀ w₀) :
    AddClosed (shiftSet A k₀) := by
  rintro s ⟨m, hm, rfl⟩ t ⟨n, hn, rfl⟩
  refine ⟨m + n + k₀, H.mem m hm n hn, ?_⟩
  ring

/-- `logShift` is superadditive along the translated size set — the shifted supermultiplicativity,
in additive form. Here the census `c` is positive on `A`, `A` is closed under grafting through the
connecting size `k₀`, and `c` is shifted supermultiplicative there with a positive factor `w₀`. -/
theorem ShiftedSupermul.superadditiveOn_logShift (H : ShiftedSupermul c A k₀ w₀) :
    SuperadditiveOn (logShift c k₀ w₀) (shiftSet A k₀) := by
  rintro s ⟨m, hm, rfl⟩ t ⟨n, hn, rfl⟩
  have hidx : m + k₀ + (n + k₀) = (m + n + k₀) + k₀ := by ring
  rw [hidx, logShift_add_k₀, logShift_add_k₀, logShift_add_k₀]
  have hcm : 0 < c m := H.pos m hm
  have hcn : 0 < c n := H.pos n hn
  have hprod : 0 < w₀ * (c m * c n) := mul_pos H.w_pos (mul_pos hcm hcn)
  have hle : w₀ * (c m * c n) ≤ c (m + n + k₀) := H.le m hm n hn
  have hlog : Real.log (w₀ * (c m * c n)) ≤ Real.log (c (m + n + k₀)) :=
    Real.log_le_log hprod hle
  rw [Real.log_mul (ne_of_gt H.w_pos) (mul_ne_zero (ne_of_gt hcm) (ne_of_gt hcn)),
    Real.log_mul (ne_of_gt hcm) (ne_of_gt hcn)] at hlog
  linarith

/-- An affine upper bound on the log-census transports to the translated
support, with the shift absorbed into the constant. -/
theorem affine_ub_shiftSet {M B : ℝ} (hub : ∀ n ∈ A, Real.log (c n) ≤ M * n + B) :
    ∀ s ∈ shiftSet A k₀,
      logShift c k₀ w₀ s ≤ M * s + (B + Real.log w₀ + |M| * k₀) := by
  rintro s ⟨n, hn, rfl⟩
  rw [logShift_add_k₀]
  have h1 : Real.log (c n) ≤ M * n + B := hub n hn
  have h2 : M * (n : ℝ) ≤ M * ((n : ℝ) + k₀) + |M| * k₀ := by
    rcases le_or_gt 0 M with hM | hM
    · have : (0 : ℝ) ≤ M * k₀ := by positivity
      nlinarith [abs_nonneg M, Nat.cast_nonneg (α := ℝ) k₀]
    · have hk : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
      have : |M| = -M := abs_of_neg hM
      nlinarith
  push_cast
  linarith

/-- **The growth rate is under the slope of any affine census bound.** With the bound
`c n · s^n ≤ Y`, which the terms of a power series `∑ c n zⁿ` convergent at `z = s > 0` satisfy,
this reads `feketeLim ≤ −log s`. Here the census `c` is positive on `A`, `A` is closed under
grafting through the connecting size `k₀`, `c` is shifted supermultiplicative there with a positive
factor `w₀`, and `A` has a positive element. -/
theorem feketeLim_logShift_le {M B : ℝ} (H : ShiftedSupermul c A k₀ w₀)
    (hub : ∀ n ∈ A, Real.log (c n) ≤ M * n + B)
    {n₁ : ℕ} (hn₁ : n₁ ∈ A) (hn₁pos : 0 < n₁) :
    feketeLim (logShift c k₀ w₀) (shiftSet A k₀) ≤ M :=
  feketeLim_le H.addClosed_shiftSet H.superadditiveOn_logShift
    (affine_ub_shiftSet (w₀ := w₀) hub) (mem_shiftSet hn₁) (by omega)

/-- **The `o(n)` quasi-power statement in census form, along the size support.** The support clause
`∀ n ∈ A` is not decoration: off the support the census can vanish and its logarithm is not a real
number. Here the census `c` is positive on `A`, `A` is closed under grafting through the connecting
size `k₀`, `c` is shifted supermultiplicative there with a positive factor `w₀`,
`log (c n) ≤ M·n + B` on `A`, `A` has a positive element and `ε > 0`. -/
theorem exists_forall_abs_log_sub_le {M B : ℝ} (H : ShiftedSupermul c A k₀ w₀)
    (hub : ∀ n ∈ A, Real.log (c n) ≤ M * n + B)
    {n₁ : ℕ} (hn₁ : n₁ ∈ A) (hn₁pos : 0 < n₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ∈ A, N ≤ n →
      |Real.log (c n) - feketeLim (logShift c k₀ w₀) (shiftSet A k₀) * n| ≤ ε * n := by
  set S : Set ℕ := shiftSet A k₀ with hSdef
  set g : ℕ → ℝ := logShift c k₀ w₀ with hgdef
  set L : ℝ := feketeLim g S with hLdef
  have hS : AddClosed S := H.addClosed_shiftSet
  have hsuper : SuperadditiveOn g S := H.superadditiveOn_logShift
  have hub' : ∀ s ∈ S, g s ≤ M * s + (B + Real.log w₀ + |M| * k₀) :=
    affine_ub_shiftSet (w₀ := w₀) hub
  -- a nonzero element of the translated support
  have hstep : ∀ ε' : ℝ, 0 < ε' → ∃ N : ℕ, ∀ n ∈ A, N ≤ n →
      |Real.log (c n) + Real.log w₀ - L * ((n : ℝ) + k₀)| ≤ ε' * ((n : ℝ) + k₀) := by
    intro ε' hε'
    have hne : n₁ + k₀ ≠ 0 := by omega
    obtain ⟨N, hN⟩ :=
      exists_forall_abs_sub_le hS hsuper hub' (mem_shiftSet hn₁) hne hε'
    refine ⟨N, fun n hn hNn => ?_⟩
    have := hN (n + k₀) (mem_shiftSet hn) (by omega)
    rw [hgdef, logShift_add_k₀] at this
    push_cast at this
    exact this
  -- absorb the shift constants into `ε`
  obtain ⟨N₀, hN₀⟩ := hstep (ε / 4) (by linarith)
  have hkey : ∃ N : ℕ, ∀ n ∈ A, N ≤ n →
      |Real.log (c n) - L * n| ≤ ε * n := by
    set D : ℝ := |Real.log w₀| + |L| * k₀ + (ε / 4) * k₀ with hDdef
    refine ⟨max (max N₀ 1) ⌈D / (ε / 2)⌉₊, fun n hn hNn => ?_⟩
    have hn0 : (1 : ℕ) ≤ n := le_trans (le_trans (le_max_right N₀ 1) (le_max_left _ _)) hNn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have hnnn : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have hbase := hN₀ n hn (le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hNn)
    have hbig : ⌈D / (ε / 2)⌉₊ ≤ n := le_trans (le_max_right _ _) hNn
    have hDbound : D ≤ ε / 2 * n := by
      have h2 : (0 : ℝ) < ε / 2 := by linarith
      have : D / (ε / 2) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hbig)
      rw [div_le_iff₀ h2] at this
      linarith
    rw [abs_le] at hbase ⊢
    have hkR : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
    have hlogw : |Real.log w₀| ≤ D := by
      have : (0 : ℝ) ≤ |L| * k₀ := by positivity
      have h4 : (0 : ℝ) ≤ (ε / 4) * k₀ := by positivity
      rw [hDdef]; linarith
    have hLk : |L| * k₀ ≤ D := by
      have h3 : (0 : ℝ) ≤ |Real.log w₀| := abs_nonneg _
      have h4 : (0 : ℝ) ≤ (ε / 4) * k₀ := by positivity
      rw [hDdef]; linarith
    have hek : (ε / 4) * k₀ ≤ D := by
      have h3 : (0 : ℝ) ≤ |Real.log w₀| := abs_nonneg _
      have : (0 : ℝ) ≤ |L| * k₀ := by positivity
      rw [hDdef]; linarith
    have hLabs : L * (k₀ : ℝ) ≤ |L| * k₀ :=
      mul_le_mul_of_nonneg_right (le_abs_self L) hkR
    have hLabs' : -(|L| * (k₀ : ℝ)) ≤ L * k₀ := by
      have := neg_abs_le L
      nlinarith
    have hwabs : Real.log w₀ ≤ |Real.log w₀| := le_abs_self _
    have hwabs' : -|Real.log w₀| ≤ Real.log w₀ := neg_abs_le _
    constructor
    · nlinarith [hbase.1, hDbound, hnR]
    · nlinarith [hbase.2, hDbound, hnR]
  exact hkey


end Fekete
