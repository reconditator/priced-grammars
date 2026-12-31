import StoreA1
import StoreA2
/- StoreA4.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A4
noncomputable section

/-! ### Chains -/

def tri : RecursiveMarkovChain (Fin 3) Unit where
  routine _ := ()
  kind v := if v = 0 then .outlet else if v = 1 then .ordinary else .call
  transition _ := PMF.pure 0
  inlet _ := 0
  returnVertex _ _ := 0
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem tri_k0 : tri.kind 0 = .outlet := rfl
theorem tri_k1 : tri.kind 1 = .ordinary := rfl
theorem tri_k2 : tri.kind 2 = .call := rfl
theorem tri_tr (v : Fin 3) : tri.transition v 0 ≠ 0 := by
  have : (PMF.pure (0 : Fin 3)) 0 = 1 := by simp
  change (PMF.pure (0 : Fin 3)) 0 ≠ 0
  rw [this]; exact one_ne_zero

def mix : RecursiveMarkovChain (Fin 3) Unit where
  routine _ := ()
  kind v := if v = 0 then .outlet else if v = 1 then .ordinary else .call
  transition _ := PMF.pure 1
  inlet _ := 0
  returnVertex _ _ := 1
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem mix_k0 : mix.kind 0 = .outlet := rfl
theorem mix_k1 : mix.kind 1 = .ordinary := rfl
theorem mix_k2 : mix.kind 2 = .call := rfl
theorem mix_cr (v x : Fin 3) (h : mix.CanReturnBy v x) : v ≠ 1 := by
  induction h with
  | outlet h => rintro rfl; rw [mix_k1] at h; cases h
  | ordinary hv ht _ ih =>
      intro _; apply ih
      have : (PMF.pure (1 : Fin 3)) _ ≠ 0 := ht
      simpa using this
  | call hc _ _ _ _ _ => rintro rfl; rw [mix_k1] at hc; cases hc
theorem mix_r1 : ∀ x, mix.returnProb 1 x = 0 := fun x => by
  by_contra h
  exact mix_cr 1 x (RecursiveMarkovChain.returnProb_ne_zero_iff.1 h) rfl
theorem mix_o1 : mix.outcomeProb (mix.pair 1 none) = 1 := by
  have h := RecursiveMarkovChain.outcomeProb_pair_none_add_tsum_eq_one (𝔠 := mix) 1
  rw [← RecursiveMarkovChain.tsum_returnProb_eq] at h
  simpa [mix_r1] using h
theorem mix_r2 : ∀ x, mix.returnProb 2 x = 0 := fun x => by
  rw [RecursiveMarkovChain.returnProb_call mix_k2]
  refine ENNReal.tsum_eq_zero.2 fun y => ?_
  change _ * mix.returnProb 1 x = 0
  rw [mix_r1, mul_zero]
theorem mix_o2 : mix.outcomeProb (mix.pair 2 none) = 1 := by
  have h := RecursiveMarkovChain.outcomeProb_pair_none_add_tsum_eq_one (𝔠 := mix) 2
  rw [← RecursiveMarkovChain.tsum_returnProb_eq] at h
  simpa [mix_r2] using h

abbrev MixT := {R : mix.OutcomePair | 0 < mix.outcomeProb R}
def A1p : MixT := ⟨⟨(1, none), trivial⟩, by
  show 0 < mix.outcomeProb ⟨(1, none), trivial⟩
  have h := mix_o1
  rw [RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 1) (o := none) trivial] at h
  rw [h]; exact one_pos⟩
def A2p : MixT := ⟨⟨(2, none), trivial⟩, by
  show 0 < mix.outcomeProb ⟨(2, none), trivial⟩
  have h := mix_o2
  rw [RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 2) (o := none) trivial] at h
  rw [h]; exact one_pos⟩
theorem A1p_snd : (A1p.1.1).2 = none := rfl
theorem A2p_snd : (A2p.1.1).2 = none := rfl
theorem A12 : A1p ≠ A2p := fun h => by
  have : (1 : Fin 3) = 2 := congrArg (fun R : {R : mix.OutcomePair | 0 < mix.outcomeProb R} => R.1.1.1) h
  exact absurd this (by decide)
open scoped Classical in
def other (S : MixT) : MixT := if S = A1p then A2p else A1p
theorem other_snd (S : MixT) : ((other S).1.1).2 = none := by
  unfold other; split <;> rfl
theorem other_ne (S : MixT) : other S ≠ S := by
  unfold other; split
  · next h => subst h; exact A12.symm
  · next h => exact Ne.symm h


/-! ### Outcome pairs of the returning loop -/

theorem mix_r00 : mix.returnProb 0 0 = 1 := by
  rw [RecursiveMarkovChain.returnProb_outlet mix_k0, if_pos rfl]
theorem mix_out0 : (0 : Fin 3) ∈ mix.outlets (mix.routine 0) := ⟨mix_k0, rfl⟩
def Z : mix.OutcomePair := ⟨(0, some 0), mix_out0⟩
theorem mix_oZ : mix.outcomeProb Z = 1 := by
  have h := RecursiveMarkovChain.returnProb_of_mem (𝔠 := mix) (v := 0) (x := 0) mix_out0
  rw [mix_r00, RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 0) (o := some 0) mix_out0] at h
  exact h.symm
theorem mix_tZ : mix.outcomeTotal Z = 1 := mix_oZ
def Zp : MixT := ⟨Z, by show 0 < mix.outcomeProb Z; rw [mix_oZ]; exact one_pos⟩
def Zt : {R : mix.OutcomePair | 0 < mix.outcomeTotal R} :=
  ⟨Z, by show 0 < mix.outcomeTotal Z; rw [mix_tZ]; exact one_pos⟩
def C21 : mix.OutcomePair := ⟨(2, some 0), mix_out0⟩
def O1 : mix.OutcomePair := ⟨(1, some 0), mix_out0⟩
def pO1 : mix.outcomeSkeleton.Production O1 := ⟨some 1, by
  show (PMF.pure (1 : Fin 3)) 1 ≠ 0
  simp⟩
theorem pO1_mult : mix.outcomeSkeleton.mult O1 pO1 O1 ≠ 0 := by
  have h : mix.outcomeSkeleton.mult O1 pO1 = Finsupp.single (mix.pair 1 (some 0)) 1 := rfl
  rw [h, RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 1) (o := some 0) mix_out0]
  show (Finsupp.single O1 1) O1 ≠ 0
  simp

def pT : mix.outcomeSkeleton.Production A2p.1 := ⟨some 0, mix_out0⟩
theorem pT_mult : mix.outcomeSkeleton.mult A2p.1 pT =
    Finsupp.single Z 1 + Finsupp.single A1p.1 1 := by
  have h : mix.outcomeSkeleton.mult A2p.1 pT =
      Finsupp.single (mix.pair 0 (some 0)) 1 + Finsupp.single (mix.pair 1 none) 1 := rfl
  rw [h, RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 0) (o := some 0) mix_out0,
    RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 1) (o := none) trivial]
  rfl
open scoped Classical in
theorem pT_row : mix.outcomeLaw.rows A2p pT ≠ 0 := by
  rw [RecursiveMarkovChain.outcomeLaw_rows]
  show mix.outcomeTable A2p.1 pT * ((mix.outcomeSkeleton.mult A2p.1 pT).prod fun S k => mix.outcomeProb S ^ k) / mix.outcomeProb A2p.1 ≠ 0
  have h1 : mix.outcomeTable A2p.1 pT = 1 := by
    show (if (0 : Fin 3) ∈ mix.outlets (mix.routine (mix.inlet 2)) then (1:ℝ≥0∞) else 0) = 1
    exact if_pos mix_out0
  have h2 : mix.outcomeProb A2p.1 = 1 := by
    have h := mix_o2
    rwa [RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 2) (o := none) trivial] at h
  have h3 : mix.outcomeProb A1p.1 = 1 := by
    have h := mix_o1
    rwa [RecursiveMarkovChain.pair_of_isOutcome (𝔠 := mix) (v := 1) (o := none) trivial] at h
  rw [h1, h2, one_mul, div_one]
  refine Finset.prod_ne_zero_iff.2 fun S hS => pow_ne_zero _ ?_
  rw [pT_mult] at hS
  rcases Finset.mem_union.1 (Finsupp.support_add hS) with h | h <;>
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  · rw [mix_oZ]; exact one_ne_zero
  · rw [h3]; exact one_ne_zero
theorem pT_off : ((Zp, 0) : MixT × ℕ) ∈ mix.offLineRefs A2p pT := by
  unfold RecursiveMarkovChain.offLineRefs
  have key : ∀ {α : Type} [DecidableEq α] (s : Finset α) (a b : α), a ≠ b → a ∈ s → a ∈ s.erase b :=
    fun s a b h1 h2 => Finset.mem_erase.2 ⟨h1, h2⟩
  have key2 : ∀ {α : Type} (i : DecidableEq α) (s : Finset α) (a b : α), a ≠ b → a ∈ s → a ∈ @Finset.erase α i s b :=
    fun i s a b h1 h2 => @key _ i s a b h1 h2
  refine key2 _ _ _ _ ?_ ?_
  · intro h
    have h1 : ((mix.noReturnRef A2p pT).1.1.1).2 = none := by
      unfold RecursiveMarkovChain.noReturnRef
      split
      · next h => exact h.choose_spec.1
      · exact rfl
    rw [← h] at h1
    have : (some 0 : Option (Fin 3)) = none := h1
    cases this
  · have h : (mix.outcomeSkeleton.componentSkeleton {R | 0 < mix.outcomeProb R}).mult A2p pT Zp ≠ 0 := by
      show mix.outcomeSkeleton.mult A2p.1 pT Z ≠ 0
      rw [pT_mult]
      simp
    exact MarkedGaltonWatson.mem_slots.2 (Nat.pos_of_ne_zero h)

def pA (R : mix.OutcomePair) : mix.outcomeSkeleton.Production R :=
  (mix.outcomeSkeleton.nonempty R).some

/-! ### Productivity and finished trees -/

theorem vm0 (v : Unit) (p : oneOutlet.vertexSkeleton.Production v) :
    oneOutlet.vertexSkeleton.mult v p = 0 := rfl
theorem one_prod : oneOutlet.vertexSkeleton.Productive := fun v =>
  .step (oneOutlet.vertexSkeleton.nonempty v).some (fun _ h => absurd rfl h)
theorem one_fin : oneOutlet.FiniteReturns := fun _ _ => Set.toFinite _
theorem one_every : (oneOutlet.everyOutletSkeleton one_fin).Productive := fun v =>
  .step ((oneOutlet.everyOutletSkeleton one_fin).nonempty v).some (fun _ h => absurd rfl h)
theorem one_at : oneOutlet.AtMostOneOutlet := fun _ a _ b _ => Subsingleton.elim a b
theorem one_r : oneOutlet.returnProb () () = 1 := by
  rw [RecursiveMarkovChain.returnProb_outlet (by rfl), if_pos rfl]
theorem one_rs (v : Unit) : ∑' x, oneOutlet.returnProb v x = 1 := by
  rw [tsum_eq_single () (fun x h => absurd (Subsingleton.elim x ()) h)]
  exact one_r
theorem one_profile (G : CountableSkeleton Unit) (h : Subsingleton (G.Production ())) :
    G.IsShareProfile (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => ?_⟩
  obtain ⟨p⟩ := G.nonempty ()
  show ∑' _ : G.Production (), (1 : ℝ≥0∞) = 1
  exact tsum_eq_single p (fun q hq => absurd (h.elim q p) hq)
theorem one_ss : Subsingleton (oneOutlet.vertexSkeleton.Production ()) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
theorem one_ss' : Subsingleton ((oneOutlet.everyOutletSkeleton one_fin).Production ()) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
theorem one_sp : oneOutlet.vertexSkeleton.IsShareProfile (fun _ _ => 1) := one_profile _ one_ss
theorem one_sp' : (oneOutlet.everyOutletSkeleton one_fin).IsShareProfile (fun _ _ => 1) :=
  one_profile _ one_ss'

theorem tri_prod : tri.vertexSkeleton.Productive := by
  have h0 : tri.vertexSkeleton.IsProductive 0 :=
    .step (tri.vertexSkeleton.nonempty 0).some (fun _ h => absurd rfl h)
  have h1 : tri.vertexSkeleton.IsProductive 1 := by
    refine .step ⟨0, Or.inl ⟨tri_k1, tri_tr 1⟩⟩ (fun S h => ?_)
    have e : tri.vertexSkeleton.mult 1 ⟨0, Or.inl ⟨tri_k1, tri_tr 1⟩⟩ = Finsupp.single 0 1 := rfl
    rw [e] at h
    obtain rfl : S = 0 := by_contra fun hn => h (Finsupp.single_eq_of_ne hn)
    exact h0
  intro v
  fin_cases v
  · exact h0
  · exact h1
  · refine .step (tri.vertexSkeleton.nonempty _).some (fun S h => ?_)
    have : S = 0 := by
      by_contra hn
      apply h
      show (tri.vertexMult 2 (tri.vertexSkeleton.nonempty 2).some.1) S = 0
      unfold RecursiveMarkovChain.vertexMult
      simp only [show tri.kind 2 = .call from rfl]
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (show S ≠ tri.inlet 2 from hn), zero_add]
      unfold RecursiveMarkovChain.callReturnMult
      split_ifs <;> first | rfl | exact Finsupp.single_eq_of_ne hn
    rw [this]; exact h0
theorem tri_prof : tri.vertexSkeleton.IsShareProfile (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun v => ?_⟩
  have hs : Subsingleton (tri.vertexSkeleton.Production v) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have key : ∀ w, tri.IsVertexStep v w → w = if v = 1 then 0 else v := by
      intro w hw
      rcases hw with ⟨hk, ht⟩ | ⟨hk, rfl⟩
      · obtain rfl : v = 1 := by
          fin_cases v
          · cases hk
          · rfl
          · cases hk
        have : (PMF.pure (0 : Fin 3)) w ≠ 0 := ht
        simpa using this
      · rw [if_neg]; rintro rfl; exact hk tri_k1
    rw [key _ a.2, key _ b.2]
  obtain ⟨p⟩ := tri.vertexSkeleton.nonempty v
  show ∑' _ : tri.vertexSkeleton.Production v, (1 : ℝ≥0∞) = 1
  exact tsum_eq_single p (fun q hq => absurd (hs.elim q p) hq)
theorem tri_r10 : tri.returnProb 1 0 = 1 := by
  rw [RecursiveMarkovChain.returnProb_ordinary tri_k1]
  have h : ∀ w, tri.transition 1 w = if w = 0 then 1 else 0 := fun w => by
    change (PMF.pure (0 : Fin 3)) w = _
    rw [PMF.pure_apply]
    split_ifs <;> rfl
  rw [tsum_eq_single 0 (fun w hw => by rw [h, if_neg hw, zero_mul]), h, if_pos rfl, one_mul,
    RecursiveMarkovChain.returnProb_outlet tri_k0, if_pos rfl]
theorem tri_rs1 : ∑' x, tri.returnProb 1 x = 1 := by
  refine le_antisymm (RecursiveMarkovChain.tsum_returnProb_le_one 1) ?_
  exact tri_r10 ▸ ENNReal.le_tsum 0
theorem tri_same : tri.SameSteps tri :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem nd {V : Type*} (G : CountableSkeleton V) {R : V} (h : G.IsProductive R) :
    Nonempty (G.Derivation R) := by
  induction h with
  | step p _ ih => exact ⟨.node p (fun S i => Classical.choice (ih S (Nat.pos_iff_ne_zero.1 i.pos)))⟩
def dv {V : Type*} (G : CountableSkeleton V) (R : V) (p : G.Production R) (h : G.mult R p = 0) :
    G.Derivation R :=
  .node p (fun S i => absurd i.pos (by simp [h]))

/-! ### The critical chain -/

def half3 : PMF (Fin 3) := PMF.ofFintype ![2⁻¹, 0, 2⁻¹] (by
  simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

def crit : RecursiveMarkovChain (Fin 3) Unit where
  routine _ := ()
  kind v := if v = 0 then .outlet else if v = 1 then .ordinary else .call
  transition _ := half3
  inlet _ := 1
  returnVertex _ _ := 1
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem c_k0 : crit.kind 0 = .outlet := rfl
theorem c_k1 : crit.kind 1 = .ordinary := rfl
theorem c_k2 : crit.kind 2 = .call := rfl
theorem c_tr0 (v : Fin 3) : crit.transition v 0 = 2⁻¹ := by
  change half3 0 = _; simp [half3]
theorem c_tr1 (v : Fin 3) : crit.transition v 1 = 0 := by
  change half3 1 = _; simp [half3]
theorem c_tr2 (v : Fin 3) : crit.transition v 2 = 2⁻¹ := by
  change half3 2 = _; simp [half3]
theorem c_out (x : Fin 3) (h : crit.kind x = .outlet) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd (c_k1.symm.trans h) (by decide)
  · exact absurd (c_k2.symm.trans h) (by decide)
theorem c_crb : crit.CanReturnBy 0 0 := .outlet c_k0
theorem c_crb1 : crit.CanReturnBy 1 0 := .ordinary c_k1 (by rw [c_tr0]; simp) c_crb
theorem c_crb2 : crit.CanReturnBy 2 0 :=
  .call (x' := 0) c_k2 (by exact ⟨c_k0, rfl⟩) (by exact c_crb1) (by exact c_crb1)
theorem c_r00 : crit.returnProb 0 0 = 1 := by
  rw [RecursiveMarkovChain.returnProb_outlet c_k0, if_pos rfl]
theorem c_r_ne (v x : Fin 3) (hx : x ≠ 0) : crit.returnProb v x = 0 := by
  by_contra h
  have := (RecursiveMarkovChain.returnProb_ne_zero_iff.1 h).kind
  exact hx (c_out x this)
theorem c_r20 : crit.returnProb 2 0 = crit.returnProb 1 0 * crit.returnProb 1 0 := by
  rw [RecursiveMarkovChain.returnProb_call c_k2, tsum_eq_single 0]
  · rfl
  · intro y hy
    change crit.returnProb 1 y * _ = 0
    rw [c_r_ne 1 y hy, zero_mul]
theorem c_r10 : crit.returnProb 1 0 = 1 := by
  have h := RecursiveMarkovChain.returnProb_ordinary (𝔠 := crit) c_k1 0
  rw [tsum_fintype, Fin.sum_univ_three, c_tr0, c_tr1, c_tr2, c_r00, c_r20, zero_mul,
    add_zero, mul_one] at h
  have hle : crit.returnProb 1 0 ≤ 1 :=
    (ENNReal.le_tsum 0).trans (RecursiveMarkovChain.tsum_returnProb_le_one 1)
  have hne : crit.returnProb 1 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, crit.returnProb 1 0 = a := ⟨_, (ENNReal.coe_toNNReal hne).symm⟩
  rw [ha] at h ⊢
  have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv two_ne_zero]; rfl
  rw [h2] at h
  norm_cast at h ⊢
  have h' := congrArg NNReal.toReal h
  push_cast at h'
  have : ((a : ℝ) - 1) ^ 2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
  exact_mod_cast (by linarith : (a : ℝ) = 1)
theorem c_r20' : crit.returnProb 2 0 = 1 := by rw [c_r20, c_r10, one_mul]

abbrev P0 : crit.ReturnPair := ⟨(0, 0), c_crb⟩
abbrev P1 : crit.ReturnPair := ⟨(1, 0), c_crb1⟩
abbrev P2 : crit.ReturnPair := ⟨(2, 0), c_crb2⟩

theorem c_pairs (r : crit.ReturnPair) : r = P0 ∨ r = P1 ∨ r = P2 := by
  obtain ⟨⟨v, x⟩, h⟩ := r
  obtain rfl : x = 0 := c_out x h.kind
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def M : Matrix crit.ReturnPair crit.ReturnPair ℝ :=
  crit.finiteReturnPairSkeleton.meanMatrix crit.finitePairLaw

/-! ### One-counter patterns -/

def mkO (B I : Type) [Fintype B] [Nonempty B] [Fintype I] [Nonempty I] (bm : B → (ℕ × Unit) →₀ ℕ)
    (im : I → (ℤ × Unit) →₀ ℕ) (h : ∀ i (y : ℤ × Unit), im i y ≠ 0 → -1 ≤ y.1) :
    OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := B
  InteriorProduction _ := I
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ := bm
  interiorMult _ := im
  neg_nBd_le_shift _ i y hy := h i y hy

def pstop : OneCounterPattern.{0} Unit :=
  mkO Unit Unit (fun _ => 0) (fun _ => 0) (fun _ _ h => absurd rfl h)
def pdown : OneCounterPattern.{0} Unit :=
  mkO Unit Unit (fun _ => 0) (fun _ => Finsupp.single (-1, ()) 1) (fun _ y h => by
    rw [Finsupp.single_apply] at h
    split_ifs at h with e
    · subst e; exact le_rfl
    · exact absurd rfl h)
def pup : OneCounterPattern.{0} Unit :=
  mkO Unit Unit (fun _ => 0) (fun _ => Finsupp.single (1, ()) 2) (fun _ y h => by
    rw [Finsupp.single_apply] at h
    split_ifs at h with e
    · subst e; show (-1 : ℤ) ≤ 1; norm_num
    · exact absurd rfl h)
def wref : (ℤ × Unit) →₀ ℕ := Finsupp.single (1, ()) 1 + Finsupp.single (-1, ()) 1
def pW : OneCounterPattern.{0} Unit :=
  mkO Bool Bool (fun b => bif b then Finsupp.single (1, ()) 1 else 0)
    (fun b => bif b then wref else 0) (fun b y h => by
      cases b
      · exact absurd rfl h
      · by_contra hc
        apply h
        show wref y = 0
        unfold wref
        have h1 : y ≠ (1, ()) := by rintro rfl; exact hc (by norm_num)
        have h2 : y ≠ (-1, ()) := by rintro rfl; exact hc le_rfl
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]; simp)

theorem pstop_mult (R : ℕ × Unit) (p : (CountableSkeleton.oneCounter pstop).Production R) :
    (CountableSkeleton.oneCounter pstop).mult R p = 0 := by
  obtain ⟨s, h⟩ := p
  cases s with
  | inl b => rfl
  | inr q =>
    ext S
    rfl
def anyP (R : ℕ × Unit) : (CountableSkeleton.oneCounter pstop).Production R :=
  ((CountableSkeleton.oneCounter pstop).nonempty R).some
theorem pstop_prod : (CountableSkeleton.oneCounter pstop).Productive := fun R =>
  .step (anyP R) (fun S h => absurd (by rw [pstop_mult]; rfl) h)
theorem pstop_prof : (CountableSkeleton.oneCounter pstop).IsShareProfile (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun R => ?_⟩
  have hs : Subsingleton ((CountableSkeleton.oneCounter pstop).Production R) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    obtain ⟨a, ha⟩ := x
    obtain ⟨b, hb⟩ := y
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (show a = b from Subsingleton.elim (α := Unit) a b)
      | inr b => exact absurd (ha.1 rfl) (fun h => by simpa using hb.2 h)
    | inr a =>
      cases b with
      | inl b => exact absurd (hb.1 rfl) (fun h => by simpa using ha.2 h)
      | inr b => exact congrArg Sum.inr (show a = b from Subsingleton.elim (α := Unit) a b)
  show ∑' _ : (CountableSkeleton.oneCounter pstop).Production R, (1 : ℝ≥0∞) = 1
  exact tsum_eq_single (anyP R) (fun q hq => absurd (hs.elim q _) hq)
theorem pstop_hom : pstop.IsShareHomogeneous (fun _ _ => 1) (fun _ _ => 1) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem pstop_ss : pstop.IsSingleShift := fun _ _ _ _ h _ => absurd rfl h
theorem pdown_nt (φ : Unit) (p : pdown.InteriorProduction φ) : pdown.interiorMult φ p ≠ 0 := by
  show Finsupp.single ((-1 : ℤ), ()) 1 ≠ 0
  simp
def q1 (φ : Unit) (p : pup.InteriorProduction φ) : ℝ := 1
theorem pup_row (Q : (CountableSkeleton.oneCounter pup).ProperLaw) {n : ℕ} (hn : pup.nBd ≤ n)
    (p : pup.InteriorProduction ()) : Q.rows (n, ()) (pup.interiorProd hn p) = 1 := by
  have h := (Q.productionLaw (n, ())).tsum_coe
  rw [tsum_eq_single (pup.interiorProd hn p) (fun b hb => ?_)] at h
  · exact h
  · have hsub : Subsingleton (pup.InteriorProduction ()) := inferInstanceAs (Subsingleton Unit)
    exfalso
    apply hb
    rw [← (pup.interiorEquiv hn ()).apply_symm_apply b]
    exact congrArg _ (Subsingleton.elim _ _)
def lawup : (CountableSkeleton.oneCounter pup).ProperLaw where
  productionLaw R := PMF.pure ((CountableSkeleton.oneCounter pup).nonempty R).some
theorem up_cycle : KilledStripWalk.HasUpCycle (pup.supportMult q1) () := by
  refine ⟨1, one_pos, .single ⟨⟨(), one_pos⟩, ?_⟩⟩
  show (Finsupp.single ((1 : ℤ), ()) 2) _ ≠ 0
  simp

/-! ### The nondegenerate pattern -/

def coin (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (bif b then a else 1 - a)) (by
    rw [Fintype.sum_bool]
    show ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)
def lawW (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) :
    (CountableSkeleton.oneCounter pW).ProperLaw where
  productionLaw R :=
    if h : R.1 < pW.nBd then
      (coin 2⁻¹ (by norm_num) (by norm_num)).map (pW.boundaryEquiv h R.2)
    else
      (coin (a R.1) (h0 _) (h1 _)).map (pW.interiorEquiv (le_of_not_gt h) R.2)
theorem map_eq {α β : Type*} (p : PMF α) (e : α ≃ β) (a : α) : p.map e (e a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    rw [if_neg (fun h => hb (e.injective h).symm)]
theorem lawW_int (a : ℕ → ℝ) (h0 h1) {n : ℕ} (hn : pW.nBd ≤ n) (p : pW.InteriorProduction ()) :
    (lawW a h0 h1).rows (n, ()) (pW.interiorProd hn p) =
      ENNReal.ofReal (bif (show Bool from p) then a n else 1 - a n) := by
  show (lawW a h0 h1).productionLaw (n, ()) (pW.interiorEquiv hn () p) = _
  unfold lawW
  simp only [dif_neg (show ¬ n < pW.nBd from not_lt.2 hn)]
  exact map_eq _ _ _
theorem lawW_pos (a : ℕ → ℝ) (h0 h1) (ha : ∀ n, 1 ≤ n → 0 < a n ∧ a n < 1) :
    CountableSkeleton.IsPositiveLaw (lawW a h0 h1) := by
  intro R x
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases h : n < pW.nBd
  · obtain ⟨b, rfl⟩ := (pW.boundaryEquiv h ()).surjective x
    show 0 < (lawW a h0 h1).productionLaw (n, ()) (pW.boundaryEquiv h () b)
    unfold lawW
    simp only [dif_pos h]
    refine lt_of_lt_of_eq ?_ (map_eq _ _ b).symm
    change 0 < ENNReal.ofReal (bif (show Bool from b) then 2⁻¹ else 1 - 2⁻¹)
    rw [ENNReal.ofReal_pos]
    cases (show Bool from b) <;> norm_num
  · have hn := le_of_not_gt h
    obtain ⟨b, rfl⟩ := (pW.interiorEquiv hn ()).surjective x
    show 0 < (lawW a h0 h1).rows (n, ()) (pW.interiorProd hn b)
    rw [lawW_int, ENNReal.ofReal_pos]
    have := ha n hn
    cases (show Bool from b) <;> simp <;> linarith [this.1, this.2]
theorem pW_prod : (CountableSkeleton.oneCounter pW).Productive := by
  intro R
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases h : n < pW.nBd
  · refine .step (pW.boundaryEquiv h () false) (fun S hS => absurd ?_ hS)
    rfl
  · have hn := le_of_not_gt h
    refine .step (pW.interiorProd hn false) (fun S hS => absurd ?_ hS)
    rfl

/-! constant interior row -/
def aq : ℕ → ℝ := fun _ => 4⁻¹
def Qq : (CountableSkeleton.oneCounter pW).ProperLaw :=
  lawW aq (fun _ => by norm_num [aq]) (fun _ => by norm_num [aq])
theorem Qq_pos : CountableSkeleton.IsPositiveLaw Qq :=
  lawW_pos _ _ _ (fun _ _ => by norm_num [aq])
theorem Qq_hom : pW.IsLawHomogeneous Qq := by
  intro n hn φ p
  obtain ⟨⟩ := φ
  show Qq.rows (n, ()) (pW.interiorProd hn p) = Qq.rows (pW.nBd, ()) (pW.interiorProd le_rfl p)
  unfold Qq
  rw [lawW_int, lawW_int]
  rfl
theorem pW_nd : ¬pW.IsDegenerateInterior := fun h => by
  have := h () (show Bool from false)
  change (0 : (ℤ × Unit) →₀ ℕ).degree = 1 at this
  simp at this

/-! the critical walk -/
def ac : ℕ → ℝ := fun n => 2⁻¹ + 1 / (4 * ((n : ℝ) + 1))
theorem ac_b (n : ℕ) : 0 ≤ ac n ∧ ac n ≤ 1 ∧ (1 ≤ n → 0 < ac n ∧ ac n < 1) := by
  have h1 : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  have h2 : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  unfold ac
  refine ⟨by linarith, by norm_num at h2 ⊢; linarith, fun _ => ⟨by linarith, by norm_num at h2 ⊢; linarith⟩⟩
def Qc : (CountableSkeleton.oneCounter pW).ProperLaw :=
  lawW ac (fun n => (ac_b n).1) (fun n => (ac_b n).2.1)
theorem Qc_pos : CountableSkeleton.IsPositiveLaw Qc := lawW_pos _ _ _ (fun n h => (ac_b n).2.2 h)
def qc (φ : Unit) (p : pW.InteriorProduction φ) : ℝ := 2⁻¹
def dc (φ : Unit) (p : pW.InteriorProduction φ) : ℝ := bif (show Bool from p) then 4⁻¹ else -4⁻¹
theorem Qc_lim (φ : Unit) (p : pW.InteriorProduction φ) :
    Tendsto (fun i : ℕ => (i : ℝ) * ((Qc.rows (i + pW.nBd, φ) (pW.interiorProd (by omega) p)).toReal - qc φ p))
      atTop (nhds (dc φ p)) := by
  obtain ⟨⟩ := φ
  have key : ∀ i : ℕ, (Qc.rows (i + pW.nBd, ()) (pW.interiorProd (by omega) p)).toReal =
      bif (show Bool from p) then ac (i + 1) else 1 - ac (i + 1) := by
    intro i
    unfold Qc
    rw [lawW_int, ENNReal.toReal_ofReal]
    · rfl
    · have h := ac_b (i + pW.nBd)
      cases (show Bool from p) <;> simp <;> linarith [h.1, h.2.1]
  have t : Tendsto (fun i : ℕ => (i : ℝ) / (4 * ((i : ℝ) + 2))) atTop (nhds 4⁻¹) := by
    have h0 : Tendsto (fun i : ℕ => (4 + 8 * (i : ℝ)⁻¹)⁻¹) atTop (nhds (4 + 8 * 0)⁻¹) :=
      ((tendsto_inv_atTop_nhds_zero_nat.const_mul 8).const_add 4).inv₀ (by norm_num)
    norm_num at h0 ⊢
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have : (i : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have e : ∀ i : ℕ, (i : ℝ) * (ac (i + 1) - 2⁻¹) = (i : ℝ) / (4 * ((i : ℝ) + 2)) := fun i => by
    unfold ac
    push_cast
    rw [add_sub_cancel_left, mul_one_div]
    congr 1
    ring
  simp only [key]
  unfold qc dc
  cases (show Bool from p)
  · refine t.neg.congr (fun i => ?_)
    simp only [cond_false]
    rw [← e]; ring
  · refine t.congr (fun i => ?_)
    simp only [cond_true]
    rw [e]
theorem pW_up (q : ∀ φ, pW.InteriorProduction φ → ℝ) (hq : ∀ p, 0 < q () p) :
    KilledStripWalk.HasUpCycle (pW.supportMult q) () := by
  refine ⟨1, one_pos, .single ⟨⟨(show Bool from true), hq _⟩, ?_⟩⟩
  show wref _ ≠ 0
  unfold wref
  simp
theorem pW_class (q : ∀ φ, pW.InteriorProduction φ → ℝ) :
    (↑(Finset.univ : Finset Unit) : Set Unit) = KilledStripWalk.indexClass (pW.supportMult q) () := by
  ext ⟨⟩
  simp only [Finset.coe_univ, Set.mem_univ, true_iff]
  exact ⟨⟨0, .refl⟩, ⟨0, .refl⟩⟩

/-! ### Row sums at most one -/

theorem pow_row (K : NonnegKernel (ℕ × Unit)) (h : ∀ i, ∑' j, K i j ≤ 1) (n : ℕ) (i : ℕ × Unit) :
    ∑' j, (K ^ n) i j ≤ 1 := by
  induction n generalizing i with
  | zero =>
    classical
    simp only [pow_zero, NonnegKernel.one_apply]
    refine le_of_eq ((tsum_eq_single i (fun b hb => if_neg (Ne.symm hb))).trans (if_pos rfl))
  | succ n ih =>
    simp only [pow_succ', NonnegKernel.mul_apply]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    exact (ENNReal.tsum_le_tsum fun k => mul_le_of_le_one_right' (ih k)).trans (h i)
theorem cn_le (K : NonnegKernel (ℕ × Unit)) (h : ∀ i, ∑' j, K i j ≤ 1) (o : ℕ × Unit) :
    K.convergenceNorm o ≤ 1 :=
  NonnegKernel.convergenceNorm_le_one (fun n => (ENNReal.le_tsum o).trans (pow_row K h n o))

abbrev Gw := CountableSkeleton.oneCounter pW
theorem Qq_int (n : ℕ) (hn : pW.nBd ≤ n) (b : Bool) :
    Qq.rows (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from b)) =
      bif b then 4⁻¹ else 3 * 4⁻¹ := by
  unfold Qq
  rw [lawW_int]
  have e4 : ENNReal.ofReal 4⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have e3 : ENNReal.ofReal (1 - 4⁻¹) = 3 * (4 : ℝ≥0∞)⁻¹ := by
    rw [show (1 - 4⁻¹ : ℝ) = 3 * 4⁻¹ by norm_num, ENNReal.ofReal_mul (by norm_num), e4]
    norm_num
  cases b
  · exact e3
  · exact e4
theorem deg_w : wref.sum (fun _ k => (k : ℝ≥0∞)) = 2 := by
  unfold wref
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  norm_num
theorem rows_le (R : ℕ × Unit) : ∑' S, Gw.meanMatrix Qq.rows R S ≤ 1 := by
  have h1 : ∑' S, Gw.meanMatrix Qq.rows R S = ∑' p, Qq.rows R p * ∑' S, (Gw.mult R p S : ℝ≥0∞) := by
    change ∑' S, ∑' p, Qq.rows R p * (Gw.mult R p S : ℝ≥0∞) = _
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
  rw [h1]
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases h : n < pW.nBd
  · rw [← (pW.boundaryEquiv h ()).tsum_eq]
    change ∑' b : Bool, _ ≤ 1
    rw [tsum_fintype, Fintype.sum_bool]
    have hf : ∑' S, (Gw.mult (n, ()) (pW.boundaryEquiv h () (show Bool from false)) S : ℝ≥0∞) = 0 :=
      ENNReal.tsum_eq_zero.2 fun S => by
        change ((0 : (ℕ × Unit) →₀ ℕ) S : ℝ≥0∞) = 0
        simp
    have ht : ∑' S, (Gw.mult (n, ()) (pW.boundaryEquiv h () (show Bool from true)) S : ℝ≥0∞) = 1 := by
      change ∑' S, ((Finsupp.single ((1 : ℕ), ()) 1 : (ℕ × Unit) →₀ ℕ) S : ℝ≥0∞) = 1
      rw [tsum_eq_single (1, ()) (fun b hb => by rw [Finsupp.single_eq_of_ne hb]; simp)]
      simp
    rw [hf, ht, mul_zero, add_zero, mul_one]
    exact (ENNReal.le_tsum _).trans (le_of_eq (Qq.productionLaw (n, ())).tsum_coe)
  · have hn := le_of_not_gt h
    rw [← (pW.interiorEquiv hn ()).tsum_eq]
    change ∑' b : Bool, _ ≤ 1
    rw [tsum_fintype, Fintype.sum_bool]
    have hf : ∑' S, (Gw.mult (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from false)) S : ℝ≥0∞) = 0 :=
      ENNReal.tsum_eq_zero.2 fun S => Nat.cast_eq_zero.2 rfl
    have ht : ∑' S, (Gw.mult (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from true)) S : ℝ≥0∞) ≤ 2 := by
      have e : ∀ S : ℕ × Unit, Gw.mult (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from true)) S =
          (Finsupp.single (n + 1, ()) 1 + Finsupp.single (n - 1, ()) 1 : (ℕ × Unit) →₀ ℕ) S := by
        rintro ⟨m, ⟨⟩⟩
        have hn1 : 1 ≤ n := hn
        change wref ((m : ℤ) - n, ()) = _
        unfold wref
        simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, and_true]
        congr 1 <;> exact if_congr (by omega) rfl rfl
      simp only [e, Finsupp.add_apply, Nat.cast_add, ENNReal.tsum_add]
      rw [tsum_eq_single (n + 1, ()) (fun b hb => by rw [Finsupp.single_eq_of_ne hb]; simp),
        tsum_eq_single (n - 1, ()) (fun b hb => by rw [Finsupp.single_eq_of_ne hb]; simp)]
      simp only [Finsupp.single_eq_same, Nat.cast_one]
      norm_num
    have key : Qq.rows (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from true)) *
          (∑' S, (Gw.mult (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from true)) S : ℝ≥0∞)) +
        Qq.rows (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from false)) *
          (∑' S, (Gw.mult (n, ()) (pW.interiorProd hn (show pW.InteriorProduction () from false)) S : ℝ≥0∞))
          ≤ 1 := by
      rw [hf, mul_zero, add_zero, Qq_int n hn]
      refine (mul_le_mul_right ht _).trans ?_
      change (4 : ℝ≥0∞)⁻¹ * 2 ≤ 1
      rw [mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by norm_num)
    exact key
theorem Qq_loc (o : ℕ × Unit) : Gw.localRate Qq.rows o ≤ 1 := cn_le _ rows_le o

theorem edge {R S : ℕ × Unit} (p : Gw.Production R) (h : Gw.mult R p S ≠ 0) :
    Gw.meanMatrix Qq.rows R S ≠ 0 := by
  intro h0
  have := (ENNReal.tsum_eq_zero.1 h0) p
  rcases mul_eq_zero.1 this with h1 | h1
  · exact (Qq_pos R p).ne' h1
  · exact h (by exact_mod_cast h1)
theorem up1 (n : ℕ) : Gw.meanMatrix Qq.rows (n, ()) (n + 1, ()) ≠ 0 := by
  by_cases h : n < pW.nBd
  · have h0 : n = 0 := by change n < 1 at h; omega
    subst h0
    refine edge (pW.boundaryEquiv h () (show Bool from true)) ?_
    change (Finsupp.single ((1 : ℕ), ()) 1 : (ℕ × Unit) →₀ ℕ) (0 + 1, ()) ≠ 0
    simp
  · have hn := le_of_not_gt h
    refine edge (pW.interiorProd hn (show pW.InteriorProduction () from true)) ?_
    change wref (((n + 1 : ℕ) : ℤ) - n, ()) ≠ 0
    rw [show ((n + 1 : ℕ) : ℤ) - n = 1 by push_cast; ring]
    unfold wref
    simp
theorem dn1 (n : ℕ) : Gw.meanMatrix Qq.rows (n + 1, ()) (n, ()) ≠ 0 := by
  have hn : pW.nBd ≤ n + 1 := by change 1 ≤ n + 1; omega
  refine edge (pW.interiorProd hn (show pW.InteriorProduction () from true)) ?_
  change wref ((n : ℤ) - ((n + 1 : ℕ) : ℤ), ()) ≠ 0
  rw [show (n : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
  unfold wref
  simp
theorem Qq_irr : (Gw.meanMatrix Qq.rows).IsIrreducible := by
  set r : ℕ × Unit → ℕ × Unit → Prop := fun a b => Gw.meanMatrix Qq.rows a b ≠ 0 with hr
  have up : ∀ n, Relation.ReflTransGen r (0, ()) (n, ()) := fun n => by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (up1 n)
  have down : ∀ n, Relation.ReflTransGen r (n, ()) (0, ()) := fun n => by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.head (dn1 n)
  rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have h : Relation.ReflTransGen r (a + 1, ()) (b, ()) := (down (a + 1)).trans (up b)
  exact Relation.TransGen.head' (up1 a) h

theorem Qq_ext : KilledBranchingWalk.extinctionVector (pW.interiorWeight Qq.rows) pW.interiorCount = 1 := by
  set w := pW.interiorWeight Qq.rows with hw
  set c := pW.interiorCount with hc
  have hwv : ∀ b : Bool, w (show pW.InteriorProduction () from b) = bif b then 4⁻¹ else 3 * 4⁻¹ := by
    intro b
    show (Qq.rows (pW.nBd, ()) (pW.interiorProd le_rfl (show pW.InteriorProduction () from b))).toNNReal = _
    rw [Qq_int]
    cases b <;> norm_num [ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat, div_eq_mul_inv]
  have hsum : ∀ f : pW.InteriorProduction () → ℝ≥0∞, ∑ p, f p =
      f (show Bool from true) + f (show Bool from false) := fun f => Fintype.sum_bool f
  have hw1 : ∑ p, w p = 1 := by
    have : ∑ p, w p = w (show Bool from true) + w (show Bool from false) := Fintype.sum_bool w
    rw [this, hwv, hwv]
    change (4 : ℝ≥0)⁻¹ + 3 * 4⁻¹ = 1
    norm_num
  set x := KilledBranchingWalk.extinctionVector w c with hx
  have hfix : KilledBranchingWalk.generatingMap w c x = x := OrderHom.map_lfp _
  have hle : x ≤ 1 := OrderHom.lfp_le _ (le_of_eq (KilledBranchingWalk.generatingMap_one w c hw1))
  set m := ⨅ n, x n with hm
  have hm1 : m ≤ 1 := (iInf_le _ 0).trans (hle 0)
  have hc0 : c (show pW.InteriorProduction () from false) = 0 := by
    show Finsupp.mapDomain Prod.fst (0 : (ℤ × Unit) →₀ ℕ) = 0
    simp
  have hc1 : c (show pW.InteriorProduction () from true) = Finsupp.single 1 1 + Finsupp.single (-1) 1 := by
    show Finsupp.mapDomain Prod.fst wref = _
    unfold wref
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hstep : ∀ n, 3 * 4⁻¹ + 4⁻¹ * (m * m) ≤ x n := by
    intro n
    have he : ∀ j : ℤ, m ≤ KilledBranchingWalk.extendOne x ((n : ℤ) + j) := fun j => by
      unfold KilledBranchingWalk.extendOne
      split_ifs
      · exact iInf_le _ _
      · exact hm1
    conv_rhs => rw [← hfix]
    rw [KilledBranchingWalk.generatingMap_apply, hsum, add_comm, hwv, hwv, hc0, hc1]
    have hsupp : (Finsupp.single (1:ℤ) 1 + Finsupp.single (-1) 1 : ℤ →₀ ℕ).support = {1, -1} := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs <;> omega
    rw [hsupp, Finset.prod_pair (by norm_num), Finsupp.support_zero, Finset.prod_empty]
    have h1 : (Finsupp.single (1:ℤ) 1 + Finsupp.single (-1) 1 : ℤ →₀ ℕ) 1 = 1 := by simp
    have h2 : (Finsupp.single (1:ℤ) 1 + Finsupp.single (-1) 1 : ℤ →₀ ℕ) (-1) = 1 := by simp
    rw [h1, h2, pow_one, pow_one, mul_one]
    have c1 : ((3 * 4⁻¹ : ℝ≥0) : ℝ≥0∞) = 3 * 4⁻¹ := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num)]; norm_num
    have c2 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) = 4⁻¹ := by
      rw [ENNReal.coe_inv (by norm_num)]; norm_num
    simp only [cond_true, cond_false, c1, c2]
    exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' (he 1) (he (-1)))) le_rfl
  have key : 3 * 4⁻¹ + 4⁻¹ * (m * m) ≤ m := le_iInf hstep
  have hm2 : 1 ≤ m := by
    have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, m = a := ⟨_, (ENNReal.coe_toNNReal hmt).symm⟩
    rw [ha] at key hm1 ⊢
    have h4 : (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num)]; norm_num
    rw [h4] at key
    norm_cast at key hm1 ⊢
    have k : (3 * 4⁻¹ + 4⁻¹ * (a * a) : ℝ) ≤ a := by exact_mod_cast key
    have k1 : (a : ℝ) ≤ 1 := by exact_mod_cast hm1
    have : (1 : ℝ) ≤ a := by nlinarith
    exact_mod_cast this
  funext n
  exact le_antisymm (hle n) (hm2.trans (iInf_le _ n))

def lawstop : (CountableSkeleton.oneCounter pstop).ProperLaw where
  productionLaw R := PMF.pure (anyP R)
theorem base_prod (φ : Unit) : pstop.baseSkeleton.IsProductive φ :=
  .step (Sum.inr ()) (fun S h => absurd (show pstop.baseSkeleton.mult φ (Sum.inr ()) S = 0 from by
    show (Finsupp.mapDomain Prod.snd (0 : (ℤ × Unit) →₀ ℕ)) S = 0
    simp) h)
theorem base_mult (φ : Unit) (p : pstop.baseSkeleton.Production φ) : pstop.baseSkeleton.mult φ p = 0 := by
  cases p with
  | inl b => show Finsupp.mapDomain Prod.snd (0 : (ℕ × Unit) →₀ ℕ) = 0; simp
  | inr q => show Finsupp.mapDomain Prod.snd (0 : (ℤ × Unit) →₀ ℕ) = 0; simp
theorem copy_prod (x : Σ _ : Unit, ℕ) : pstop.levelCopy.IsProductive x := by
  obtain ⟨e, he⟩ := pstop.exists_keptSet x
  refine .step ⟨e, he⟩ (fun S h => absurd ?_ h)
  have h0 : pstop.baseSkeleton.mult x.1 e.1 = 0 := base_mult _ _
  have hc : CountableSkeleton.LabeledCopy.copyMult pstop.baseSkeleton (fun _ => ℕ) e = 0 := by
    unfold CountableSkeleton.LabeledCopy.copyMult
    refine Finset.sum_eq_zero fun z _ => ?_
    have := z.1.2
    exact absurd this (by simp [h0])
  change (CountableSkeleton.LabeledCopy.copyMult pstop.baseSkeleton (fun _ => ℕ) e).comapDomain some
    (Option.some_injective _).injOn S = 0
  rw [hc]
  rfl
theorem proj_prod (x : Unit) : pstop.oneRuleProjection.IsProductive x := by
  refine .step (Classical.arbitrary (pstop.InteriorProduction x)) (fun S h => absurd ?_ h)
  show (Finsupp.mapDomain Prod.snd (0 : (ℤ × Unit) →₀ ℕ)) S = 0
  simp
theorem up_lim (p : pup.InteriorProduction ()) :
    Tendsto (fun i => (lawup.rows (i + pup.nBd, ()) (pup.interiorProd (by omega) p)).toReal)
      atTop (nhds (q1 () p)) := by
  have : ∀ i : ℕ, (lawup.rows (i + pup.nBd, ()) (pup.interiorProd (by omega) p)).toReal = 1 := fun i => by
    rw [pup_row]; rfl
  simp only [this]
  exact tendsto_const_nhds
theorem up_sum (C : Set Unit) (hC : () ∈ C) (z : ℝ) (v : Unit → ℝ) :
    KilledStripWalk.expMean q1 pup.interiorMult C z v () = 2 * (z * v ()) := by
  classical
  unfold KilledStripWalk.expMean
  have hs : (Finsupp.single ((1 : ℤ), ()) 2 : (ℤ × Unit) →₀ ℕ).support = {(1, ())} :=
    Finsupp.support_single_ne_zero _ two_ne_zero
  change ∑ p : Unit, 1 * ∑ y ∈ (Finsupp.single ((1 : ℤ), ()) 2 : (ℤ × Unit) →₀ ℕ).support with y.2 ∈ C,
    (((Finsupp.single ((1 : ℤ), ()) 2 : (ℤ × Unit) →₀ ℕ) y : ℕ) : ℝ) * (z ^ y.1 * v y.2) = _
  rw [Fintype.sum_unique, hs, Finset.filter_singleton, if_pos hC, Finset.sum_singleton,
    Finsupp.single_eq_same]
  simp
theorem up_h (z : ℝ) (hz : 1 ≤ z) :
    2 ≤ KilledStripWalk.expMean q1 pup.interiorMult Set.univ z (fun _ => 1) () := by
  rw [up_sum _ (Set.mem_univ _)]
  linarith
theorem up_h2 (z : ℝ) (hz : 1 ≤ z) (v : Unit → ℝ) (hv : ∀ φ, 0 < v φ) :
    ∃ φ ∈ KilledStripWalk.indexClass (pup.supportMult q1) (), 3 / 2 * v φ <
      KilledStripWalk.expMean q1 pup.interiorMult (KilledStripWalk.indexClass (pup.supportMult q1) ()) z v φ := by
  have h : () ∈ KilledStripWalk.indexClass (pup.supportMult q1) () := ⟨⟨0, .refl⟩, ⟨0, .refl⟩⟩
  refine ⟨(), h, ?_⟩
  rw [up_sum _ h]
  have := hv ()
  have : v () ≤ z * v () := le_mul_of_one_le_left this.le hz
  linarith

theorem mat (r : ∀ φ, pW.InteriorProduction φ → ℝ) (F : ℤ × Unit → ℝ) (hF : F (1, ()) + F (-1, ()) = F (1,()) + F (-1,())) :
    ∑ y ∈ pW.interiorRefs () with y.2 = (), pW.refMean r () y * F y =
      r () (show Bool from true) * (F (1, ()) + F (-1, ())) := by
  classical
  rw [Finset.filter_true_of_mem (fun y _ => Subsingleton.elim _ _),
    ← pW.sum_mul_sum_support_eq_refMean r () F]
  change ∑ b : Bool, r () b * ∑ y ∈ (bif b then wref else 0 : (ℤ × Unit) →₀ ℕ).support,
    (((bif b then wref else 0 : (ℤ × Unit) →₀ ℕ)) y : ℝ) * F y = _
  rw [Fintype.sum_bool]
  simp only [cond_true, cond_false, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero]
  congr 1
  have hs : wref.support = {(1, ()), (-1, ())} := by
    ext ⟨j, ⟨⟩⟩
    unfold wref
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have h1 : wref (1, ()) = 1 := by
    unfold wref
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp), add_zero]
  have h2 : wref (-1, ()) = 1 := by
    unfold wref
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp), zero_add]
  rw [hs, Finset.sum_pair (by simp), h1, h2]
  simp [Nat.cast_one]
theorem m1 : ∀ φ ∈ (Finset.univ : Finset Unit),
    ∑ ψ ∈ (Finset.univ : Finset Unit), pW.expMatrix qc 1 φ ψ * (1 : ℝ) = 1 := by
  intro φ _
  obtain ⟨⟩ := φ
  rw [Fintype.sum_unique, mul_one]
  unfold OneCounterPattern.expMatrix
  rw [show (default : Unit) = () from rfl, mat qc (fun y => (1:ℝ) ^ y.1) rfl]
  norm_num [qc]
theorem m2 : ∀ ψ ∈ (Finset.univ : Finset Unit),
    ∑ φ ∈ (Finset.univ : Finset Unit), (1 : ℝ) * pW.expMatrix qc 1 φ ψ = 1 := by
  intro φ _
  obtain ⟨⟩ := φ
  rw [Fintype.sum_unique, one_mul]
  have := m1 () (Finset.mem_univ _)
  rw [Fintype.sum_unique, mul_one] at this
  exact this
theorem m3 : ∑ φ ∈ (Finset.univ : Finset Unit), (1 : ℝ) *
    ∑ ψ ∈ (Finset.univ : Finset Unit), pW.shiftExpMatrix qc 1 φ ψ * (1 : ℝ) = 0 := by
  simp only [Fintype.sum_unique, mul_one, one_mul]
  unfold OneCounterPattern.shiftExpMatrix
  rw [show (default : Unit) = () from rfl, mat qc (fun y => (y.1 : ℝ) * (1:ℝ) ^ y.1) rfl]
  norm_num
theorem m4 : 0 < ∑ φ ∈ (Finset.univ : Finset Unit), (1 : ℝ) *
    ∑ ψ ∈ (Finset.univ : Finset Unit), pW.expMatrix dc 1 φ ψ * (1 : ℝ) := by
  simp only [Fintype.sum_unique, mul_one, one_mul]
  unfold OneCounterPattern.expMatrix
  rw [show (default : Unit) = () from rfl, mat dc (fun y => (1:ℝ) ^ y.1) rfl]
  norm_num [dc]

/-! ### Kernels -/

def K1 : NonnegKernel Unit := fun _ _ => 1
theorem K1_irr : K1.IsIrreducible := fun _ _ => .single one_ne_zero
theorem K1_pow (n : ℕ) : (K1 ^ n) () () = 1 := by
  induction n with
  | zero =>
    classical
    simp [NonnegKernel.one_apply]
  | succ n ih =>
    rw [pow_succ', NonnegKernel.mul_apply, tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb)]
    show 1 * (K1 ^ n) () () = 1
    rw [one_mul, ih]
theorem K1_cn : K1.convergenceNorm () ≤ 1 :=
  NonnegKernel.convergenceNorm_le_one (fun n => (K1_pow n).le)
theorem K1_cn' : K1.convergenceNorm () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top K1_cn
theorem K1_rec : K1.IsRRecurrent () := by
  have hc : K1.convergenceNorm () = 1 := by
    unfold NonnegKernel.convergenceNorm
    simp only [K1_pow, ENNReal.one_rpow]
    exact limsup_const 1
  intro h
  rw [NonnegKernel.isRTransient_iff_evalENNReal, hc, inv_one] at h
  apply h
  rw [PowerSeries.evalENNReal_apply]
  simp only [NonnegKernel.transitionSeries, PowerSeries.coeff_mk, K1_pow, one_pow, mul_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

def K0 : NonnegKernel Unit := fun _ _ => 0
theorem K0_green : K0.green () () = 1 := by
  classical
  rw [NonnegKernel.green_apply, tsum_eq_single 0 (fun n hn => ?_)]
  · rw [pow_zero]; simp [NonnegKernel.one_apply]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ', NonnegKernel.mul_apply]
    exact ENNReal.tsum_eq_zero.2 fun k => by show (0:ℝ≥0∞) * _ = 0; rw [zero_mul]
theorem K0_ref : K0.IsMartinReference (fun _ => 1) := by
  intro y
  have : K0.refGreen (fun _ => 1) y = 1 := by
    unfold NonnegKernel.refGreen
    rw [tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb), one_mul]
    exact K0_green
  rw [this]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
theorem K0_ref1 : K0.IsMartinReference (Pi.single () 1) := by
  have : (Pi.single () 1 : Unit → ℝ≥0∞) = fun _ => 1 := by
    funext u; simp
  rw [this]; exact K0_ref
theorem K0_sub : K0.IsSubstochastic := by
  intro i
  show ∑' _ : Unit, (0:ℝ≥0∞) ≤ 1
  simp

def Kw : NonnegKernel ℕ := fun x y => if y = x + 1 then 1 else 0
def πw : ℕ → ℝ≥0∞ := Pi.single 0 1
theorem Kw_pow (n x y : ℕ) : (Kw ^ n) x y = if y = x + n then 1 else 0 := by
  induction n generalizing x with
  | zero =>
    classical
    rw [pow_zero, NonnegKernel.one_apply]
    exact if_congr (by omega) rfl rfl
  | succ n ih =>
    rw [pow_succ', NonnegKernel.mul_apply, tsum_eq_single (x + 1)]
    · rw [ih, show Kw x (x+1) = 1 from if_pos rfl, one_mul]
      exact if_congr (by omega) rfl rfl
    · intro b hb
      rw [show Kw x b = 0 from if_neg hb, zero_mul]
theorem Kw_green (x y : ℕ) : Kw.green x y = if x ≤ y then 1 else 0 := by
  rw [NonnegKernel.green_apply]
  simp only [Kw_pow]
  split_ifs with h
  · rw [tsum_eq_single (y - x) (fun n hn => if_neg (by omega)), if_pos (by omega)]
  · exact ENNReal.tsum_eq_zero.2 fun n => if_neg (by omega)
theorem Kw_refG (y : ℕ) : Kw.refGreen πw y = 1 := by
  unfold NonnegKernel.refGreen
  rw [tsum_eq_single 0 (fun b hb => by simp [πw, hb]), Kw_green, if_pos (Nat.zero_le _)]
  simp [πw]
theorem Kw_ref : Kw.IsMartinReference πw := fun y => by
  rw [Kw_refG]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
theorem Kw_fin (i : ℕ) : (Function.support (Kw i)).Finite :=
  (Set.finite_singleton (i+1)).subset (fun y hy => by
    by_contra h
    exact hy (if_neg h))
def limpt : (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞) := (fun _ => 1, fun _ => 0)
theorem lim_mem : limpt ∈ closure (Set.range (NonnegKernel.martinEmbedding Kw πw)) := by
  have t : Tendsto (fun n => NonnegKernel.martinEmbedding Kw πw n) atTop (nhds limpt) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => ?_) (tendsto_pi_nhds.2 fun x => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop x] with n hn
      simp [NonnegKernel.martinKernel, Kw_green, Kw_refG, hn]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop x] with n hn
      rw [Set.indicator_of_notMem]
      simp; omega
  exact mem_closure_of_tendsto t (Eventually.of_forall fun n => Set.mem_range_self n)
def qpt : Kw.MartinCompactification πw := ⟨limpt, lim_mem⟩
theorem qpt_mem : qpt ∈ Kw.martinBoundary πw := rfl

/-! ### The chain of rules -/

def kc (n : ℕ) (p : Bool) : ℕ := bif p then 1 else 0
def gc (n : ℕ) (p : Bool) : ℝ≥0 := bif p then 1 else 2/3
def mc (n : ℕ) (p : Bool) : ℝ≥0∞ := 2⁻¹
abbrev Ch := CountableSkeleton.chain (fun _ => Bool) kc
theorem gc_pos (n : ℕ) (p : Bool) : 0 < gc n p := by cases p <;> norm_num [gc]
theorem mc_ok (n : ℕ) (p : Bool) : 0 < mc n p ∧ mc n p ≠ ⊤ := by
  refine ⟨?_, ?_⟩ <;> simp [mc]
theorem Ch_phi (x : ℕ → ℝ≥0∞) (n : ℕ) :
    Ch.chargedPhiAtShares gc mc x n = (2⁻¹ / (1 + x (n+1)) + 2⁻¹ / ((2/3 : ℝ≥0) : ℝ≥0∞))⁻¹ := by
  rw [CountableSkeleton.chargedPhiAtShares_apply]
  change (∑' p : Bool, _)⁻¹ = _
  rw [tsum_fintype, Fintype.sum_bool]
  have h1 : Ch.prodCharge gc x (R := n) true = 1 + x (n+1) := by
    unfold CountableSkeleton.prodCharge
    change (1 : ℝ≥0∞) + ∑ S ∈ (Finsupp.single (n+1) 1 : ℕ →₀ ℕ).support,
      ((Finsupp.single (n+1) 1 : ℕ →₀ ℕ) S : ℝ≥0∞) * x S = _
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
      Nat.cast_one, one_mul]
  have h0 : Ch.prodCharge gc x (R := n) false = ((2/3 : ℝ≥0) : ℝ≥0∞) := by
    unfold CountableSkeleton.prodCharge
    change ((2/3 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (Finsupp.single (n+1) 0 : ℕ →₀ ℕ).support,
      ((Finsupp.single (n+1) 0 : ℕ →₀ ℕ) S : ℝ≥0∞) * x S = _
    rw [Finsupp.single_zero, Finsupp.support_zero, Finset.sum_empty, add_zero]
  show (2⁻¹ / Ch.prodCharge gc x (R := n) true + 2⁻¹ / Ch.prodCharge gc x (R := n) false)⁻¹ = _
  rw [h1, h0]

/-! ### Solved charges of the chain -/

def sh (n : ℕ) (p : Bool) : ℝ≥0∞ := mc n p
theorem two3 : ((2/3 : ℝ≥0) : ℝ≥0∞) = 2/3 := by
  rw [ENNReal.coe_div (by norm_num)]; rfl
theorem Ch_one : Ch.chargedPhiAtShares gc mc (fun _ => 1) = fun _ => 1 := by
  funext n
  rw [Ch_phi]
  have h1 : (2⁻¹ : ℝ≥0∞) / (1 + 1) = ((1/4 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_inv two_ne_zero]; rfl,
      show (1 + 1 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_div two_ne_zero]
    congr 1; norm_num
  have h2 : (2⁻¹ : ℝ≥0∞) / ((2/3 : ℝ≥0) : ℝ≥0∞) = ((3/4 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_inv two_ne_zero]; rfl,
      ← ENNReal.coe_div (by norm_num)]
    congr 1
    rw [div_div_eq_mul_div]; norm_num
  rw [h1, h2, ← ENNReal.coe_add, show (1/4 + 3/4 : ℝ≥0) = 1 by norm_num, ENNReal.coe_one, inv_one]
theorem Ch_solved1 : Ch.IsSolvedCharge gc mc (fun _ => 1) :=
  ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top, Ch_one⟩
theorem Ch_fixed (y : ℕ → ℝ≥0∞) (h : Ch.chargedPhiAtShares gc mc y = y) : Ch.IsSolvedCharge gc mc y := by
  have key : ∀ n, 0 < y n ∧ y n ≠ ⊤ := fun n => by
    have e : (2⁻¹ / (1 + y (n+1)) + 2⁻¹ / ((2/3 : ℝ≥0) : ℝ≥0∞))⁻¹ = y n := by
      rw [← Ch_phi]; exact congrFun h n
    have hb : (2⁻¹ : ℝ≥0∞) / ((2/3 : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨by simp, ENNReal.coe_ne_top⟩
    have ht : (2⁻¹ : ℝ≥0∞) / ((2/3 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (by simp) (by norm_num)
    have ha : (2⁻¹ : ℝ≥0∞) / (1 + y (n+1)) ≠ ⊤ :=
      ENNReal.div_ne_top (by simp) (by simp)
    rw [← e]
    exact ⟨ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ha, ht⟩),
      ENNReal.inv_ne_top.2 (fun h0 => hb (add_eq_zero.1 h0).2)⟩
  exact ⟨fun n => (key n).1, fun n => (key n).2, h⟩
theorem Ch_lfp : Ch.IsSolvedCharge gc mc (Ch.chargedLfp gc mc) :=
  Ch_fixed _ (OrderHom.map_lfp _)
theorem Ch_gfp : Ch.IsSolvedCharge gc mc (OrderHom.gfp (Ch.chargedPhiAtShares gc mc)) :=
  Ch_fixed _ (OrderHom.map_gfp _)
theorem Ch_pass : ∀ n : ℕ, ∃ p, kc n p ≠ 0 := fun _ => ⟨true, one_ne_zero⟩
theorem Ch_stop : ∀ n : ℕ, ∃ p, kc n p = 0 := fun _ => ⟨false, rfl⟩
theorem Ch_prof : Ch.IsShareProfile mc := by
  refine ⟨fun n p => mc_ok n p, fun n => ?_⟩
  show ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
  rw [tsum_fintype, Fintype.sum_bool]
  exact ENNReal.inv_two_add_inv_two
theorem Ch_floor : Ch.HasChargeFloor gc :=
  ⟨2/3, by norm_num, fun n p => by
    cases (show Bool from p)
    · exact le_rfl
    · show (2/3 : ℝ≥0) ≤ 1
      rw [div_le_one] <;> norm_num⟩
theorem Ch_bdd : Ch.IsBoundedCharge gc :=
  ⟨1, fun n p => by
    cases (show Bool from p)
    · show (2/3 : ℝ≥0) ≤ 1
      rw [div_le_one] <;> norm_num
    · exact le_rfl⟩
theorem Ch_fin : Ch.IsFinishing Ch_prof.rootChoiceLaw.rows := by
  have hm : ∀ n, CountableSkeleton.chainMean kc Ch_prof.rootChoiceLaw.rows n = 2⁻¹ := fun n => by
    show ∑' p : Bool, (2⁻¹ : ℝ≥0∞) * (kc n p : ℝ≥0∞) = 2⁻¹
    rw [tsum_fintype, Fintype.sum_bool]
    simp [kc]
  refine (CountableSkeleton.chain_isFinishing_iff_tsum_inv_eq_top (bd := 1) Ch_prof.rootChoiceLaw ?_ ?_
    (fun n => by rw [hm]; simp)).2 ?_
  · intro n p
    change (Ch.refCount (R := n) p) ≤ 1
    unfold CountableSkeleton.refCount
    change (Finsupp.single (n+1) (kc n p)).sum (fun _ k => k) ≤ 1
    rw [Finsupp.sum_single_index rfl]
    cases (show Bool from p) <;> simp [kc]
  · refine ⟨2⁻¹, by simp, fun n => ?_⟩
    unfold CountableSkeleton.terminalShare
    have ht : Ch.IsTerminal (R := n) (show Bool from false) := by
      show Finsupp.single (n+1) 0 = 0
      exact Finsupp.single_zero _
    exact ENNReal.le_tsum (f := fun p : {p : Ch.Production n // Ch.IsTerminal p} =>
      Ch_prof.rootChoiceLaw.rows n p.1) ⟨_, ht⟩
  · simp only [hm, Finset.prod_const, Finset.card_range, ENNReal.inv_pow, inv_inv]
    refine top_le_iff.1 ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
    exact ENNReal.tsum_le_tsum fun j => one_le_pow₀ one_le_two

/-! ### The critical height of the critical chain -/

theorem c_univ : (Finset.univ : Finset crit.ReturnPair) = {P0, P1, P2} := by
  ext r
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact c_pairs r
theorem P01 : P0 ≠ P1 := fun h => absurd (congrArg (fun r : crit.ReturnPair => r.1.1) h) (by decide)
theorem P02 : P0 ≠ P2 := fun h => absurd (congrArg (fun r : crit.ReturnPair => r.1.1) h) (by decide)
theorem P12 : P1 ≠ P2 := fun h => absurd (congrArg (fun r : crit.ReturnPair => r.1.1) h) (by decide)
theorem c_sum (f : crit.ReturnPair → ℝ) : ∑ r, f r = f P0 + f P1 + f P2 := by
  rw [c_univ, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simpa using P12
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨P01, P02⟩

theorem c_row (r : crit.ReturnPair) (p : crit.finiteReturnPairSkeleton.Production r) :
    crit.finitePairLaw r p = (crit.returnWeight r.1.1 p.1 *
      ((crit.returnMult r.1.1 r.1.2 p.1).prod fun S k => crit.returnProb S.1 S.2 ^ k) /
        crit.returnProb r.1.1 r.1.2).toReal := by
  exact congrArg ENNReal.toReal (RecursiveMarkovChain.pairLaw_rows r p)
open scoped Classical in
theorem c_mean (r S : crit.ReturnPair) : M r S =
    ∑ s ∈ Finset.univ.filter (crit.IsReturnStep r.1.1 r.1.2), (crit.returnWeight r.1.1 s *
      ((crit.returnMult r.1.1 r.1.2 s).prod fun S k => crit.returnProb S.1 S.2 ^ k) /
        crit.returnProb r.1.1 r.1.2).toReal * (crit.returnMult r.1.1 r.1.2 s S.1 : ℝ) := by
  have h : M r S = ∑ p : crit.finiteReturnPairSkeleton.Production r,
      (crit.returnWeight r.1.1 p.1 *
      ((crit.returnMult r.1.1 r.1.2 p.1).prod fun S k => crit.returnProb S.1 S.2 ^ k) /
        crit.returnProb r.1.1 r.1.2).toReal * (crit.returnMult r.1.1 r.1.2 p.1 S.1 : ℝ) := by
    change (∑ p : crit.finiteReturnPairSkeleton.Production r,
      crit.finitePairLaw r p * (crit.finiteReturnPairSkeleton.mult r p S : ℝ)) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [c_row]
    rfl
  rw [h]
  symm
  refine Finset.sum_bij' (fun s hs => ⟨s, (Finset.mem_filter.1 hs).2⟩) (fun p _ => p.1)
    (fun _ _ => Finset.mem_univ _) (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem step1 (s : Option (Fin 3)) : crit.IsReturnStep 1 0 s ↔ s = some 0 ∨ s = some 2 := by
  cases s with
  | none =>
    change crit.kind 1 = .outlet ↔ _
    rw [c_k1]; simp
  | some w =>
    change (crit.kind 1 = .ordinary ∧ crit.transition 1 w ≠ 0 ∧ crit.CanReturnBy w 0) ∨
      (crit.kind 1 = .call ∧ _) ↔ _
    rw [c_k1]
    have : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp
    rcases this with rfl | rfl | rfl
    · simp [c_tr0, c_crb]
    · simp [c_tr1]
    · simp [c_tr2, c_crb2]
theorem step2 (s : Option (Fin 3)) : crit.IsReturnStep 2 0 s ↔ s = some 0 := by
  cases s with
  | none =>
    change crit.kind 2 = .outlet ↔ _
    rw [c_k2]; simp
  | some w =>
    change (crit.kind 2 = .ordinary ∧ _) ∨
      (crit.kind 2 = .call ∧ w ∈ crit.outlets (crit.routine (crit.inlet 2)) ∧
        crit.CanReturnBy (crit.inlet 2) w ∧ crit.CanReturnBy (crit.returnVertex 2 w) 0) ↔ _
    rw [c_k2]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩)
      · cases h
      · exact congrArg some (c_out w h.1)
    · intro h
      obtain rfl := Option.some.inj h
      exact Or.inr ⟨rfl, ⟨c_k0, rfl⟩, c_crb1, c_crb1⟩
theorem step0 (s : Option (Fin 3)) : crit.IsReturnStep 0 0 s ↔ s = none := by
  cases s with
  | none => exact iff_of_true c_k0 rfl
  | some w =>
    change (crit.kind 0 = .ordinary ∧ _) ∨ (crit.kind 0 = .call ∧ _) ↔ _
    rw [c_k0]; simp

theorem mult1a (w : Fin 3) : crit.returnMult 1 0 (some w) = Finsupp.single (w, 0) 1 := rfl
theorem mult2a : crit.returnMult 2 0 (some 0) = Finsupp.single (1, 0) 1 + Finsupp.single (1, 0) 1 := rfl
theorem M0 (S : crit.ReturnPair) : M P0 S = 0 := by
  classical
  rw [c_mean]
  have : Finset.univ.filter (crit.IsReturnStep 0 0) = {none} := by
    ext s; simp [step0]
  change ∑ s ∈ Finset.univ.filter (crit.IsReturnStep 0 0), _ = 0
  rw [this, Finset.sum_singleton]
  simp [RecursiveMarkovChain.returnMult]
theorem M1 (S : crit.ReturnPair) : M P1 S =
    2⁻¹ * ((Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ℕ) S.1 : ℝ) +
      2⁻¹ * ((Finsupp.single (2, 0) 1 : Fin 3 × Fin 3 →₀ ℕ) S.1 : ℝ) := by
  classical
  rw [c_mean]
  have : Finset.univ.filter (crit.IsReturnStep 1 0) = {some 0, some 2} := by
    ext s; simp [step1]
  change ∑ s ∈ Finset.univ.filter (crit.IsReturnStep 1 0), (crit.returnWeight 1 s *
      ((crit.returnMult 1 0 s).prod fun S k => crit.returnProb S.1 S.2 ^ k) /
        crit.returnProb 1 0).toReal * (crit.returnMult 1 0 s S.1 : ℝ) = _
  rw [this, Finset.sum_pair (by decide), mult1a, mult1a]
  have w0 : crit.returnWeight 1 (some 0) = 2⁻¹ := by
    change (if crit.kind 1 = .ordinary then crit.transition 1 0 else 1) = _
    rw [if_pos c_k1, c_tr0]
  have w2 : crit.returnWeight 1 (some 2) = 2⁻¹ := by
    change (if crit.kind 1 = .ordinary then crit.transition 1 2 else 1) = _
    rw [if_pos c_k1, c_tr2]
  rw [w0, w2, Finsupp.prod_single_index (h := fun (S : Fin 3 × Fin 3) (k : ℕ) => crit.returnProb S.1 S.2 ^ k) (pow_zero _), Finsupp.prod_single_index (h := fun (S : Fin 3 × Fin 3) (k : ℕ) => crit.returnProb S.1 S.2 ^ k) (pow_zero _),
    c_r00, c_r20', c_r10]
  norm_num
theorem M2 (S : crit.ReturnPair) : M P2 S =
    ((Finsupp.single (1, 0) 1 + Finsupp.single (1, 0) 1 : Fin 3 × Fin 3 →₀ ℕ) S.1 : ℝ) := by
  classical
  rw [c_mean]
  have : Finset.univ.filter (crit.IsReturnStep 2 0) = {some 0} := by
    ext s; simp [step2]
  change ∑ s ∈ Finset.univ.filter (crit.IsReturnStep 2 0), (crit.returnWeight 2 s *
      ((crit.returnMult 2 0 s).prod fun S k => crit.returnProb S.1 S.2 ^ k) /
        crit.returnProb 2 0).toReal * (crit.returnMult 2 0 s S.1 : ℝ) = _
  rw [this, Finset.sum_singleton, mult2a]
  have w0 : crit.returnWeight 2 (some 0) = 1 := by
    change (if crit.kind 2 = .ordinary then crit.transition 2 0 else 1) = _
    rw [if_neg (by rw [c_k2]; decide)]
  rw [w0, ← Finsupp.single_add, Finsupp.prod_single_index (h := fun (S : Fin 3 × Fin 3) (k : ℕ) => crit.returnProb S.1 S.2 ^ k) (pow_zero _), c_r10, c_r20']
  norm_num

theorem M10 : M P1 P0 = 2⁻¹ := by
  rw [M1, show P0.1 = (0, 0) from rfl, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
  norm_num
theorem M11 : M P1 P1 = 0 := by
  rw [M1, show P1.1 = (1, 0) from rfl, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_of_ne (by decide)]
  norm_num
theorem M12 : M P1 P2 = 2⁻¹ := by
  rw [M1, show P2.1 = (2, 0) from rfl, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]
  norm_num
theorem M21 : M P2 P1 = 2 := by
  rw [M2, show P1.1 = (1, 0) from rfl, Finsupp.add_apply, Finsupp.single_eq_same]
  norm_num
theorem M22 : M P2 P2 = 0 := by
  rw [M2, show P2.1 = (2, 0) from rfl, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide)]
  norm_num

def C : Set crit.ReturnPair := {P1, P2}
theorem C1 : P1 ∈ C := Or.inl rfl
theorem C2 : P2 ∈ C := Or.inr rfl
theorem C0 : P0 ∉ C := by
  rintro (h | h)
  · exact P01 h
  · exact P02 h
open scoped Classical in
def B : Matrix crit.ReturnPair crit.ReturnPair ℝ := M.blockOn C
theorem B0 (i : crit.ReturnPair) : B P0 i = 0 ∧ B i P0 = 0 := by
  unfold B Matrix.blockOn
  simp only [Matrix.of_apply]
  exact ⟨if_neg (fun h => C0 h.1), if_neg (fun h => C0 h.2)⟩
theorem Bin {i j : crit.ReturnPair} (hi : i ∈ C) (hj : j ∈ C) : B i j = M i j := by
  unfold B Matrix.blockOn
  simp only [Matrix.of_apply]
  exact if_pos ⟨hi, hj⟩
def vv (r : crit.ReturnPair) : ℝ := if r.1.1 = 0 then 0 else if r.1.1 = 1 then 1 else 2
theorem Bv : B *ᵥ vv = vv := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [c_sum]
  rcases c_pairs i with rfl | rfl | rfl
  · simp [(B0 _).1, vv]
  · rw [(B0 _).2, Bin C1 C1, Bin C1 C2, M11, M12]
    simp [vv]
  · rw [(B0 _).2, Bin C2 C1, Bin C2 C2, M21, M22]
    simp [vv]
theorem B3 : B * B * B = B := by
  ext i j
  simp only [Matrix.mul_apply, c_sum]
  rcases c_pairs i with rfl | rfl | rfl <;> rcases c_pairs j with rfl | rfl | rfl <;>
    simp only [(B0 _).1, (B0 _).2, Bin C1 C1, Bin C1 C2, Bin C2 C1, Bin C2 C2, M11, M12, M21, M22] <;>
    norm_num

theorem rad : spectralRadius ℂ (B.map Complex.ofReal) = 1 := by
  haveI : Nonempty crit.ReturnPair := ⟨P0⟩
  set A := B.map Complex.ofReal with hA
  have h3 : A * A * A = A := by
    have := congrArg (fun X => Complex.ofRealHom.mapMatrix X) B3
    simp only [map_mul] at this
    exact this
  have h1 : (1 : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun r => (vv r : ℂ), ?_, ?_⟩
    · intro h
      have := congrFun h P1
      simp [vv] at this
    · have : A *ᵥ (fun r => (vv r : ℂ)) = fun r => (vv r : ℂ) := by
        funext i
        have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun Bv i)
        simpa [hA, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, this, sub_self]
  have hle : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ℝ≥0∞) ≤ 1 := fun z hz => by
    have hm := spectrum.subset_polynomial_aeval A (Polynomial.X * Polynomial.X * Polynomial.X - Polynomial.X)
      ⟨z, hz, rfl⟩
    simp only [map_sub, map_mul, Polynomial.aeval_X, h3, sub_self, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X] at hm
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hm
    have : z * ((z - 1) * (z + 1)) = 0 := by linear_combination hm
    have hz1 : ‖z‖ ≤ 1 := by
      rcases mul_eq_zero.1 this with h | h
      · simp [h]
      · rcases mul_eq_zero.1 h with h | h
        · rw [sub_eq_zero.1 h]; simp
        · rw [eq_neg_of_add_eq_zero_left h]; simp
    have : ‖z‖₊ ≤ 1 := hz1
    exact_mod_cast this
  refine le_antisymm (iSup₂_le hle) ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ A) => (‖z‖₊ : ℝ≥0∞)) 1 h1)
  simp

theorem C_class : Matrix.IsClass M C := by
  classical
  have h12 : Matrix.Reachable M P1 P2 := Matrix.reachable_of_apply_pos (by rw [M12]; norm_num)
  have h21 : Matrix.Reachable M P2 P1 := Matrix.reachable_of_apply_pos (by rw [M21]; norm_num)
  have h11 : Matrix.Reachable M P1 P1 := ⟨2, two_pos, by
    rw [pow_two, Matrix.mul_apply, c_sum, M10, M0, M11, M12, M21]; norm_num⟩
  have h22 : Matrix.Reachable M P2 P2 := ⟨2, two_pos, by
    have h20 : M P2 P0 = 0 := by
      rw [M2, show P0.1 = (0, 0) from rfl, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide)]
      norm_num
    rw [pow_two, Matrix.mul_apply, c_sum, h20, M21, M22, M12]; norm_num⟩
  refine ⟨⟨P1, C1⟩, ?_, ?_⟩
  · rintro i (rfl | rfl) j (rfl | rfl)
    exacts [h11, h12, h21, h22]
  · intro v hv _
    rcases c_pairs v with rfl | rfl | rfl
    · obtain ⟨c, _, k, hk, hpos⟩ := hv
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ', Matrix.mul_apply] at hpos
      simp [M0] at hpos
    · exact C1
    · exact C2

theorem height : 1 ≤ crit.returnHeight 1 0 := by
  classical
  have hC : crit.finiteReturnPairSkeleton.IsFinishingCriticalClass crit.finitePairLaw C := by
    refine ⟨⟨C_class, ?_⟩, fun R _ => RecursiveMarkovChain.extinctionVector_finitePairLaw R⟩
    have e : (Matrix.blockOn (crit.finiteReturnPairSkeleton.meanMatrix crit.finitePairLaw) C) = B := by
      unfold B M
      congr!
    rw [e]; exact rad
  have h := Skeleton.criticalHeight_of_mem_isFinishingCriticalClass
    (RecursiveMarkovChain.isProperLaw_finitePairLaw (𝔠 := crit)) hC C1
  have hm : ∀ i j, 0 ≤ M i j := fun i j => by
    rcases c_pairs i with rfl | rfl | rfl
    · rw [M0]
    · rw [M1]; positivity
    · rw [M2]; positivity
  have h1 := DepthTail.one_le_classHeight hm hC.1
  unfold RecursiveMarkovChain.returnHeight
  rw [dif_pos c_crb1]
  refine le_trans h1 (le_of_eq ?_)
  symm
  convert h
  all_goals (unfold M; rfl)

/-! ### The critical binary law code -/

def lc : LawCode := [[([], (1, 1)), ([0, 0], (1, 1))]]
theorem lc_ne : lc.NoEmptyRow := fun i hi => by
  have : i = 0 := by simpa [lc] using hi
  subst this
  exact List.cons_ne_nil _ _
def lx : LawCode × List ℕ := (lc, [0])
abbrev G1 := LawCode.skeleton lc lc_ne
abbrev q := LawCode.law lc lc_ne
theorem lc_one (i : Fin lc.length) : i = ⟨0, by decide⟩ := by
  apply Fin.ext
  have h1 := i.2
  have h2 : lc.length = 1 := rfl
  show i.val = 0
  omega
theorem law_half (i : Fin lc.length) (p : G1.Production i) : q i p = 1/2 := by
  obtain rfl := lc_one i
  have : ∀ p : Fin 2, ((LawCode.prob ((lc.row 0).get p).2 : ℚ) : ℝ) = 1/2 := fun p => by
    fin_cases p <;>
    · show (((((1:ℕ) : ℚ) / (((1:ℕ):ℚ) + 1)) : ℚ) : ℝ) = 1/2
      norm_num
  exact this p
theorem lawh (p : Fin 2) : q ⟨0, by decide⟩ p = 1/2 := law_half _ _
theorem Gsum (f : ∀ p : G1.Production ⟨0, by decide⟩, ℝ) :
    ∑ p, f p = f (show Fin 2 from 0) + f (show Fin 2 from 1) := Fin.sum_univ_two f
theorem gen (s : Fin lc.length → ℝ) (i : Fin lc.length) :
    G1.generatingMap q s i = 1/2 + 1/2 * s ⟨0, by decide⟩ ^ 2 := by
  obtain rfl := lc_one i
  have h : G1.generatingMap q s ⟨0, by decide⟩ = ∑ p, q ⟨0, by decide⟩ p * ∏ j, s j ^ G1.mult ⟨0, by decide⟩ p j := rfl
  haveI : Unique (Fin lc.length) := ⟨⟨⟨0, by decide⟩⟩, lc_one⟩
  have e0 : ∀ j, G1.mult ⟨0, by decide⟩ (show Fin 2 from 0) j = 0 := fun j => by
    obtain rfl := lc_one j; decide
  have e1 : ∀ j, G1.mult ⟨0, by decide⟩ (show Fin 2 from 1) j = 2 := fun j => by
    obtain rfl := lc_one j; decide
  rw [h, Gsum]
  simp only [Fintype.prod_unique, e0, e1, pow_zero, mul_one]
  rw [show (default : Fin lc.length) = ⟨0, by decide⟩ from lc_one _]
  show q ⟨0, by decide⟩ (show Fin 2 from 0) + q ⟨0, by decide⟩ (show Fin 2 from 1) * _ = _
  rw [lawh 0, lawh 1]
theorem iter (k : ℕ) (i : Fin lc.length) :
    (k : ℝ) / (k + 2) ≤ (G1.generatingMap q)^[k] 0 i ∧ (G1.generatingMap q)^[k] 0 i ≤ 1 ∧
      0 ≤ (G1.generatingMap q)^[k] 0 i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', gen]
    obtain ⟨h1, h2, h3⟩ := ih ⟨0, by decide⟩
    set a := (G1.generatingMap q)^[k] 0 ⟨0, by decide⟩ with ha
    refine ⟨?_, by nlinarith, by nlinarith⟩
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : ((k : ℝ) / (k + 2)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    refine le_trans ?_ (show 1/2 + 1/2 * ((k : ℝ) / (k + 2)) ^ 2 ≤ 1/2 + 1/2 * a ^ 2 by linarith)
    push_cast
    rw [div_pow, ← sub_nonneg]
    have e : 1 / 2 + 1 / 2 * ((k:ℝ) ^ 2 / (k + 2) ^ 2) - (k + 1) / (k + 1 + 2) =
        2 / ((k + 2) ^ 2 * (k + 3)) := by
      field_simp
      ring
    rw [e]; positivity
theorem lc_ext (i : Fin lc.length) : G1.extinctionVector q i = 1 := by
  rw [Skeleton.extinctionVector_apply]
  refine le_antisymm (ciSup_le fun k => (iter k i).2.1) ?_
  have hb : BddAbove (Set.range fun k => (G1.generatingMap q)^[k] 0 i) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (iter k i).2.1⟩
  have t : Tendsto (fun k : ℕ => (k : ℝ) / (k + 2)) atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 + 2 * (k : ℝ)⁻¹)⁻¹) atTop (nhds (1 + 2 * 0)⁻¹) :=
      ((tendsto_inv_atTop_nhds_zero_nat.const_mul 2).const_add 1).inv₀ (by norm_num)
    norm_num at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  exact le_of_tendsto' t (fun k => (iter k i).1.trans (le_ciSup hb k))
theorem lc_fin : lc.IsFinishingLaw := by
  refine ⟨lc_ne, ⟨fun i p => by show 0 ≤ q i p; rw [law_half]; norm_num, fun i => ?_⟩,
    fun i p => by show 0 < q i p; rw [law_half]; norm_num, lc_ext⟩
  obtain rfl := lc_one i
  refine (Gsum (fun p => q ⟨0, by decide⟩ p)).trans ?_
  show q ⟨0, by decide⟩ (show Fin 2 from 0) + q ⟨0, by decide⟩ (show Fin 2 from 1) = 1
  rw [lawh 0, lawh 1]
  norm_num
theorem lc_mm : G1.meanMatrix q = 1 := by
  ext i j
  obtain rfl := lc_one i
  obtain rfl := lc_one j
  have e0 : G1.mult ⟨0, by decide⟩ (show Fin 2 from 0) ⟨0, by decide⟩ = 0 := by decide
  have e1 : G1.mult ⟨0, by decide⟩ (show Fin 2 from 1) ⟨0, by decide⟩ = 2 := by decide
  simp only [Skeleton.meanMatrix, Matrix.of_apply]
  rw [Gsum (fun p => q ⟨0, by decide⟩ p * (G1.mult ⟨0, by decide⟩ p ⟨0, by decide⟩ : ℝ)),
    Matrix.one_apply_eq]
  rw [e0, e1]
  show q ⟨0, by decide⟩ (show Fin 2 from 0) * ((0:ℕ):ℝ) + q ⟨0, by decide⟩ (show Fin 2 from 1) * ((2:ℕ):ℝ) = 1
  rw [lawh 0, lawh 1]
  norm_num
theorem lc_set : RatMatrixCode.listedSet [0] lc.length = {⟨0, by decide⟩} := by decide
theorem lc_mem : (⟨0, by decide⟩ : Fin lc.length) ∈ RatMatrixCode.listedSet [0] lc.length := by
  rw [lc_set]; exact Finset.mem_singleton_self _
theorem lc_class : (G1.meanMatrix q).IsClass ↑(RatMatrixCode.listedSet [0] lc.length) := by
  rw [lc_mm, lc_set, Finset.coe_singleton]
  refine ⟨Set.singleton_nonempty _, ?_, fun v _ _ => lc_one v⟩
  rintro i rfl j rfl
  exact Matrix.reachable_of_apply_pos (by rw [Matrix.one_apply_eq]; exact one_pos)
theorem lc_rad : (G1.meanMatrix q).componentRadius (RatMatrixCode.listedSet [0] lc.length) = 1 := by
  rw [Matrix.componentRadius_eq, lc_mm, lc_set]
  have e : (1 : Matrix (Fin lc.length) (Fin lc.length) ℝ).blockOn
      (↑({⟨0, by decide⟩} : Finset (Fin lc.length))) = 1 := by
    ext i j
    obtain rfl := lc_one i
    obtain rfl := lc_one j
    simp [Matrix.blockOn]
  rw [e]
  unfold Matrix.realRadius
  haveI : Nonempty (Fin lc.length) := ⟨⟨0, by decide⟩⟩
  rw [Matrix.spectralRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 1)
    (fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num) (fun _ => one_pos)
    (fun i => by simp [Matrix.one_mulVec])]
  simp
theorem lx_ok : lx.1.IsFinishingLaw ∧ ∃ (hr : lx.1.NoEmptyRow),
    ((lx.1.skeleton hr).meanMatrix (lx.1.law hr)).IsClass ↑(RatMatrixCode.listedSet lx.2 (List.length lx.1)) ∧
    ((lx.1.skeleton hr).meanMatrix (lx.1.law hr)).componentRadius (RatMatrixCode.listedSet lx.2 (List.length lx.1)) = 1 :=
  ⟨lc_fin, lc_ne, lc_class, lc_rad⟩

/-! ### Small remaining objects -/

def fc : CountableSkeleton.FiniteGrammarCode := [[([0], (0, 0), (0, 0))]]
theorem fc_top : (CountableSkeleton.FiniteGrammarCode.skeleton fc).chargedLfp
    (CountableSkeleton.FiniteGrammarCode.charge fc)
    (CountableSkeleton.FiniteGrammarCode.listedShares fc) 0 = ⊤ := by
  set G := CountableSkeleton.FiniteGrammarCode.skeleton fc with hG
  set x := G.chargedLfp (CountableSkeleton.FiniteGrammarCode.charge fc)
    (CountableSkeleton.FiniteGrammarCode.listedShares fc) with hx
  have h : G.chargedPhiAtShares (CountableSkeleton.FiniteGrammarCode.charge fc)
    (CountableSkeleton.FiniteGrammarCode.listedShares fc) x = x := OrderHom.map_lfp _
  have h0 := congrFun h 0
  rw [CountableSkeleton.chargedPhiAtShares_apply] at h0
  obtain ⟨p0⟩ := G.nonempty 0
  have hs : ∀ a : G.Production 0, a = p0 := fun a => by
    have e : (CountableSkeleton.FiniteGrammarCode.rows fc 0).length = 1 := rfl
    exact Fin.ext (by
      have h1 := Fin.isLt (show Fin (CountableSkeleton.FiniteGrammarCode.rows fc 0).length from a)
      have h2 := Fin.isLt (show Fin (CountableSkeleton.FiniteGrammarCode.rows fc 0).length from p0)
      show Fin.val (show Fin (CountableSkeleton.FiniteGrammarCode.rows fc 0).length from a) =
        Fin.val (show Fin (CountableSkeleton.FiniteGrammarCode.rows fc 0).length from p0)
      omega)
  rw [tsum_eq_single p0 (fun q hq => absurd (hs q) hq)] at h0
  have hr : CountableSkeleton.FiniteGrammarCode.rows fc 0 = [([0], (0, 0), (0, 0))] := rfl
  have hg : ∀ p : G.Production 0, (CountableSkeleton.FiniteGrammarCode.rows fc 0).get p =
      ([0], (0, 0), (0, 0)) := fun p => by
    refine List.mem_singleton.1 ?_
    rw [← hr]
    exact List.get_mem _ _
  have hm : CountableSkeleton.FiniteGrammarCode.listedShares fc 0 p0 = 1 := by
    unfold CountableSkeleton.FiniteGrammarCode.listedShares CountableSkeleton.FiniteGrammarCode.shareNumerator
    rw [hg]
    exact HY.Store.ofFrac_one
  have hc : G.prodCharge (CountableSkeleton.FiniteGrammarCode.charge fc) x (R := 0) p0 = 1 + x 0 := by
    unfold CountableSkeleton.prodCharge
    have e1 : CountableSkeleton.FiniteGrammarCode.charge fc 0 p0 = 1 := by
      unfold CountableSkeleton.FiniteGrammarCode.charge
      rw [hg]
      norm_num
    have e2 : G.mult 0 p0 = Finsupp.single 0 1 := by
      change (((CountableSkeleton.FiniteGrammarCode.rows fc 0).get p0).1.map
        fun S => Finsupp.single S 1).sum = _
      rw [hg]
      simp
    rw [e1, e2, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, ENNReal.coe_one, Nat.cast_one, one_mul]
  rw [hm, hc, one_div, inv_inv] at h0
  by_contra hne
  exact one_ne_zero ((ENNReal.add_left_inj hne).1 (h0.trans (zero_add _).symm))

theorem sp_h (n : ℕ) : ((fun _ : ℕ => (1:ℝ)) n)⁻¹ = (fun _ : ℕ => (1/2 : ℝ)) n +
    ((fun _ : ℕ => (1:ℝ)) n + (fun _ : ℕ => (1:ℝ)) (n+1))⁻¹ := by norm_num
theorem ns : ¬Summable (fun _ : ℕ => (1:ℝ)) := fun h =>
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

theorem rp : REPred fun x : Unit × Unit => (fun _ _ : Unit => True) x.1 x.2 := by
  have : ComputablePred fun _ : Unit × Unit => True :=
    ⟨fun _ => .isTrue trivial, (Computable.const true).of_eq fun _ => by simp⟩
  exact this.to_re

def cJ : MarkedGaltonWatson.Sample (fun _ : Unit => Unit) → Finset (MarkedGaltonWatson.Address Unit) :=
  fun _ => ∅
theorem cJ_stop : MarkedGaltonWatson.IsStoppingLine cJ := by
  refine ⟨fun _ => by intro a ha; exact absurd ha (Finset.notMem_empty a), fun t => ?_⟩
  by_cases h : (∅ : Finset (MarkedGaltonWatson.Address Unit)) = t
  · have : {ω | cJ ω = t} = Set.univ := Set.eq_univ_of_forall fun _ => h
    rw [this]; exact MeasurableSet.univ
  · have : {ω | cJ ω = t} = ∅ := Set.eq_empty_of_forall_notMem fun _ h' => h h'
    rw [this]; exact @MeasurableSet.empty _ (_)

def c0 : (R : Unit) → Unit → Unit →₀ ℕ := fun _ _ => 0
def c2 : (R : Unit) → Unit → Unit →₀ ℕ := fun _ _ => Finsupp.single () 2
def mu : (R : Unit) → Measure Unit := fun _ => Measure.dirac ()
instance (R : Unit) : IsProbabilityMeasure (mu R) := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
theorem mc0 : MarkedGaltonWatson.MeasurableChildren c0 := fun _ _ => measurable_const
theorem mc2 : MarkedGaltonWatson.MeasurableChildren c2 := fun _ _ => measurable_const
theorem lp_hv : MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw c2 mu) • (fun _ => 1 : Unit → ℝ≥0∞)
    = (2 : ℝ≥0∞) • (fun _ => 1 : Unit → ℝ≥0∞) := by
  funext R
  show ∑' S, MultitypeGaltonWatson.meanKernel (MarkedGaltonWatson.offspringLaw c2 mu) R S * 1 = 2 * 1
  rw [tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb),
    MarkedGaltonWatson.meanKernel_offspringLaw_apply (μ := mu) mc2]
  simp [c2, mu]
theorem lp_h2 (R : Unit) : ∫⁻ x, (∑' S, ((c2 R x) S : ℝ≥0∞) * 1) ^ 2 ∂mu R ≤ (2 * 1) ^ 2 + 1 * 1 := by
  have : ∀ x : Unit, (∑' S, ((c2 R x) S : ℝ≥0∞) * 1) = 2 := fun x => by
    rw [tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb)]
    simp [c2]
  simp only [this]
  rw [lintegral_const]
  simp [mu]

def d0 : Unit → Measure (Unit → ℕ) := fun _ => Measure.dirac 0
instance (R : Unit) : IsProbabilityMeasure (d0 R) := inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
theorem d0_nf (C : Finset Unit) : ¬MultitypeGaltonWatson.IsFinalSet d0 C := by
  rintro ⟨⟨R, hR⟩, h⟩
  have := h R hR
  simp [d0] at this
def geo : PMF ℕ := ⟨fun n => 2⁻¹ ^ (n+1), ENNReal.summable.hasSum_iff.2 (by
  simp only [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])⟩
def hv : Unit → Measure (Unit → ℕ) := fun _ => (geo.map (fun n (_ : Unit) => 2^(n+1))).toMeasure
instance (R : Unit) : IsProbabilityMeasure (hv R) := inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))
theorem hv_top (a b : Unit) : MultitypeGaltonWatson.lmeanMatrix hv a b = ⊤ := by
  rw [MultitypeGaltonWatson.lmeanMatrix_apply]
  unfold hv
  rw [← PMF.toMeasure_map _ geo (measurable_of_countable _), lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_countable']
  have : ∀ n : ℕ, ((2^(n+1) : ℕ) : ℝ≥0∞) * geo.toMeasure {n} = 1 := fun n => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    show ((2^(n+1) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (n+1) = 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow]
  simp only [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
def M1m : Matrix Unit Unit ℝ := fun _ _ => 1
theorem hv_mm : MultitypeGaltonWatson.HasMeanMatrixWhereFinite hv M1m :=
  ⟨fun _ _ => zero_le_one, fun a b h => absurd (hv_top a b) h, fun _ _ _ => one_pos⟩
theorem hv_nf (C : Finset Unit) : ¬MultitypeGaltonWatson.IsFinalSet hv C := by
  rintro ⟨⟨R, hR⟩, h⟩
  have hC : C = {()} := by
    ext ⟨⟩; simp only [Finset.mem_singleton, iff_true]; exact hR
  have h1 := h R hR
  rw [hC] at h1
  simp only [Finset.sum_singleton] at h1
  have h2 : ∀ᵐ x ∂hv R, x () ≠ 1 := by
    unfold hv
    rw [← PMF.toMeasure_map _ geo (measurable_of_countable _)]
    rw [ae_map_iff (measurable_of_countable _).aemeasurable (Set.to_countable _).measurableSet]
    refine Filter.Eventually.of_forall fun n => ?_
    have : 2 ≤ 2^(n+1) := by
      calc 2 = 2^1 := rfl
        _ ≤ 2^(n+1) := Nat.pow_le_pow_right two_pos (by omega)
    show 2^(n+1) ≠ 1
    omega
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact hx2 hx1

def halts (n : ℕ) (c : Nat.Partrec.Code) : ℝ≥0∞ :=
  open Classical in if (c.eval n).Dom then 1 else 0
theorem h1 (n : ℕ) (c : Nat.Partrec.Code) (h : (c.eval n).Dom) : 1 ≤ halts n c := by
  unfold halts; rw [if_pos h]
theorem h0 (n : ℕ) (c : Nat.Partrec.Code) (h : ¬(c.eval n).Dom) : halts n c ≤ 0 := by
  unfold halts; rw [if_neg h]

theorem uret : oneOutlet.IsUnitReturnTable oneOutlet.returnProb :=
  RecursiveMarkovChain.isUnitReturnTable_returnProb one_rs
theorem vk0 (t : Unit → Unit → ℝ≥0∞) (v w : Unit) : oneOutlet.visitKernel t v w = 0 := rfl
theorem urad : (oneOutlet.visitKernel oneOutlet.returnProb).toMatrix.realRadius ≤ 1 := by
  have : (oneOutlet.visitKernel oneOutlet.returnProb).toMatrix = 0 := by
    ext i j
    simp [NonnegKernel.toMatrix, vk0]
  rw [this]
  unfold Matrix.realRadius
  rw [show (0 : Matrix Unit Unit ℝ).map Complex.ofReal = 0 by ext; simp, spectrum.spectralRadius_zero]
  simp
theorem cert : oneOutlet.vertexSkeleton.chargePerNode (fun _ _ => 1) oneOutlet.vertexLaw.rows +
    oneOutlet.visitKernel (fun _ _ => 1) • (fun _ => 1 : Unit → ℝ≥0∞) ≤ fun _ => 1 := by
  intro v
  have h2 : (oneOutlet.visitKernel (fun _ _ => 1) • (fun _ => 1 : Unit → ℝ≥0∞)) v = 0 := by
    show ∑' w, oneOutlet.visitKernel (fun _ _ => 1) v w * 1 = 0
    simp [vk0]
  rw [Pi.add_apply, h2, add_zero]
  show ∑' p, oneOutlet.vertexLaw.rows v p * ((1 : ℝ≥0) : ℝ≥0∞) ≤ 1
  simp only [ENNReal.coe_one, mul_one]
  exact (oneOutlet.vertexLaw.productionLaw v).tsum_coe.le
theorem sup1 : oneOutlet.IsReturnSupersolution (fun _ _ => 1) :=
  ⟨fun v h => (nomatch (show RecursiveMarkovChain.VertexKind.outlet = .ordinary from h)),
    fun _ _ => le_rfl,
    fun v h => (nomatch (show RecursiveMarkovChain.VertexKind.outlet = .call from h))⟩
theorem mix_at : mix.AtMostOneOutlet := fun _ a ha b hb => by
  have : ∀ x : Fin 3, mix.kind x = .outlet → x = 0 := fun x h => by
    fin_cases x
    · rfl
    · exact absurd (mix_k1.symm.trans h) (by decide)
    · exact absurd (mix_k2.symm.trans h) (by decide)
  rw [this a ha.1, this b hb.1]

/-! ### The sigma grammar -/

abbrev Gs : Unit → CountableSkeleton Unit := fun _ => oneOutlet.vertexSkeleton
abbrev ss : Unit → Unit := fun _ => ()
theorem lfp1 : oneOutlet.vertexSkeleton.chargedLfp (fun _ _ => 1) (fun _ _ => 1) () = 1 := by
  have h : ∀ x, oneOutlet.vertexSkeleton.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1) x () = 1 := fun x => by
    rw [CountableSkeleton.chargedPhiAtShares_apply]
    obtain ⟨p⟩ := oneOutlet.vertexSkeleton.nonempty ()
    have hc : ∀ p, oneOutlet.vertexSkeleton.prodCharge (fun _ _ => 1) x (R := ()) p = 1 := fun p => by
      unfold CountableSkeleton.prodCharge
      rw [vm0, Finsupp.support_zero, Finset.sum_empty, add_zero, ENNReal.coe_one]
    rw [tsum_eq_single p (fun q hq => absurd (one_ss.elim q p) hq), hc, div_one, inv_one]
  have := congrFun (OrderHom.map_lfp (oneOutlet.vertexSkeleton.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1))) ()
  rw [h] at this
  exact this.symm

def γG : ∀ j R, (Gs j).Production R → ℝ≥0 := fun _ _ _ => 1
def mG : ∀ j R, (Gs j).Production R → ℝ≥0∞ := fun _ _ _ => 1
def γ0 : Unit → ℝ≥0 := fun _ => 1
def m0 : Unit → ℝ≥0∞ := fun _ => 1
theorem sig_out (j : (CountableSkeleton.sigmaStart Gs ss).Production none) :
    (CountableSkeleton.sigmaStart Gs ss).pricingOutput
      (CountableSkeleton.sigmaStartRows Gs ss γG γ0) (CountableSkeleton.sigmaStartRows Gs ss mG m0)
      ((CountableSkeleton.sigmaStart Gs ss).chargedLfp
        (CountableSkeleton.sigmaStartRows Gs ss γG γ0) (CountableSkeleton.sigmaStartRows Gs ss mG m0)) none j = 1 := by
  have hst : CountableSkeleton.startProdCharge Gs ss γG mG γ0 () = 2 := by
    unfold CountableSkeleton.startProdCharge
    have e : (Gs ()).chargedLfp (γG ()) (mG ()) (ss ()) = 1 := lfp1
    rw [e]
    show ((1:ℝ≥0) : ℝ≥0∞) + 1 = 2
    rw [ENNReal.coe_one, one_add_one_eq_two]
  have hn := CountableSkeleton.chargedLfp_sigmaStart_none (G := Gs) (s := ss) γG mG γ0 m0
  rw [tsum_eq_single () (fun b hb => absurd (Subsingleton.elim b ()) hb), hst,
    show m0 () = 1 from rfl, one_div, inv_inv] at hn
  have hfix := congrFun (OrderHom.map_lfp ((CountableSkeleton.sigmaStart Gs ss).chargedPhiAtShares
    (CountableSkeleton.sigmaStartRows Gs ss γG γ0) (CountableSkeleton.sigmaStartRows Gs ss mG m0))) none
  have h := CountableSkeleton.tsum_pricingOutput (G := CountableSkeleton.sigmaStart Gs ss)
    (γ := CountableSkeleton.sigmaStartRows Gs ss γG γ0) (m := CountableSkeleton.sigmaStartRows Gs ss mG m0)
    (x := (CountableSkeleton.sigmaStart Gs ss).chargedLfp
      (CountableSkeleton.sigmaStartRows Gs ss γG γ0) (CountableSkeleton.sigmaStartRows Gs ss mG m0)) (R := none)
    (by rw [hn]; exact two_pos) (by rw [hn]; exact ENNReal.ofNat_ne_top) hfix
  have hsub : Subsingleton ((CountableSkeleton.sigmaStart Gs ss).Production none) :=
    inferInstanceAs (Subsingleton Unit)
  rw [tsum_eq_single j (fun b hb => absurd (hsub.elim b j) hb)] at h
  exact h

end
end HY.Store.A4
