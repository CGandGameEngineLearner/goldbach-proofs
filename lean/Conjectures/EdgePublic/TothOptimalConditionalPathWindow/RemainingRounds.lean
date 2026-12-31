import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingOperator

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 3: Remaining-Network Round Dissipation (Discrete Eq. `(7)`) -/

set_option maxHeartbeats 700000 in
/-- A round of `2*d` consecutive layers `[s, s + 2*d)` (not crossing the seam `numLayers d N`) is
remaining-jump-free if NO edge switch touching `occAt ∪ remBlockedAtLayer` fires on any of its layers. -/
def RemJumpFreeRound (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) : Prop :=
  s.val + 2 * d ≤ numLayers d N ∧
  ∀ _hs : s.val + 2 * d ≤ numLayers d N, ∀ k : Fin (2 * d),
    let sk : Fin (numLayers d N) := ⟨s.val + k.val, by have := k.isLt; omega⟩
    let Bk := γ.occAt sk ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω
    ∀ z ∈ Bk, ω (Sum.inl (edgeSwOf hL hd sk z)) = false

set_option maxHeartbeats 700000 in
lemma remBlocked_union_const_through_round (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    {s : Fin (numLayers d N)} (hjf : γ.RemJumpFreeRound P ω s) :
    ∀ (k : ℕ) (hk : k ≤ 2 * d) (hi : s.val + k < numLayers d N),
      let sk : Fin (numLayers d N) := ⟨s.val + k, by have := hjf.1; omega⟩
      γ.occAt sk ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω =
        γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω := by
  intro k; induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hi
    have hprev := ih (by omega) (by omega)
    set sk : Fin (numLayers d N) := ⟨s.val + k, by have := hjf.1; omega⟩
    set sk1 : Fin (numLayers d N) := ⟨s.val + (k + 1), by have := hjf.1; omega⟩
    have hlt : sk.val + 1 < numLayers d N := by dsimp only [sk]; have := hjf.1; omega
    have hocc_eq : γ.occAt sk1 = γ.occAt sk := by
      ext z; simp only [occAt, Finset.mem_image, Finset.mem_univ, true_and]
      have hstay : ∀ a : Fin j, γ.pos a sk1.castSucc = γ.pos a sk.castSucc := fun a => by
        have h1 : γ.pos a sk1.castSucc = γ.pos a sk.succ := congrArg (γ.pos a) (Fin.ext (by dsimp [sk, sk1]; omega))
        rw [h1, ← γ.realizes_layerPerm hω.1 a sk]
        have hmem : γ.pos a sk.castSucc ∈ γ.occAt sk ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        have hbf := hjf.2 hjf.1 ⟨k, by omega⟩ _ hmem
        simp only [layerPerm, Equiv.coe_fn_mk]; rw [hbf]; rfl
      simp_rw [hstay]
    have hblk_eq : remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk1 ω =
        remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω := by
      ext z; simp only [remBlockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
      have hinv := remBlockedSet_inv hL hd hN (Equiv.swap x y) P ω (Sum.inl (sk, z))
      have hstep_stay : ∀ w, w ∈ remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω →
          remNetPerm hL hd hN (Equiv.swap x y) ω (Sum.inl (sk, w)) = Sum.inl (sk1, w) := by
        intro w hw
        have hbf := hjf.2 hjf.1 ⟨k, by omega⟩ w (Finset.mem_union_right _ hw)
        change remBasePerm hd hN (Equiv.swap x y) (Sum.inl (sk, layerPerm hL hd ω sk w)) = _
        have hlp : layerPerm hL hd ω sk w = w := by simp only [layerPerm, Equiv.coe_fn_mk]; rw [hbf]; rfl
        rw [hlp]; simp only [remBasePerm, Equiv.coe_fn_mk, hlt, dite_true, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext (by dsimp [sk, sk1]; omega)
      constructor
      · intro hz1
        -- Pull back one step along `(remNetPerm σ ω).symm`:
        set w := layerPerm hL hd ω sk z
        have hpre : remNetPerm hL hd hN (Equiv.swap x y) ω (Sum.inl (sk, w)) = Sum.inl (sk1, z) := by
          change remBasePerm hd hN (Equiv.swap x y) (Sum.inl (sk, layerPerm hL hd ω sk (layerPerm hL hd ω sk z))) = _
          rw [layerPerm_involutive]; simp only [remBasePerm, Equiv.coe_fn_mk, hlt, dite_true, Sum.inl.injEq, Prod.mk.injEq, and_true]
          exact Fin.ext (by dsimp [sk, sk1]; omega)
        have hw_blk : Sum.inl (sk, w) ∈ remBlockedSet hL hd hN (Equiv.swap x y) P ω :=
          (remBlockedSet_inv hL hd hN (Equiv.swap x y) P ω _).mp (hpre.symm ▸ hz1)
        have hbf := hjf.2 hjf.1 ⟨k, by omega⟩ w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_blk⟩))
        have hzw : z = w := by
          have : layerPerm hL hd ω sk w = w := by simp only [layerPerm, Equiv.coe_fn_mk]; rw [hbf]; rfl
          rw [← layerPerm_involutive hL hd ω sk z]; exact this
        rw [hzw]; exact hw_blk
      · intro hz
        rw [← hstep_stay z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)]
        exact hinv.mpr hz
    dsimp only; rw [hocc_eq, hblk_eq]; exact hprev

set_option maxHeartbeats 700000 in
lemma remBlocked_union_const_of_remJumpFree (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    {s : Fin (numLayers d N)} (hjf : γ.RemJumpFreeRound P ω s) :
    ∀ (k : ℕ) (hk : k < 2 * d),
      let sk : Fin (numLayers d N) := ⟨s.val + k, by have := hjf.1; omega⟩
      γ.occAt sk ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P sk ω =
        γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω := by
  intro k hk
  exact γ.remBlocked_union_const_through_round P hω hjf k hk.le (by have := hjf.1; omega)

set_option maxHeartbeats 700000 in
private lemma rem_anchor_sum {d L : ℕ} [NeZero L] (hL : Even L)
    (m : Fin (2 * d)) (f : Tor d L → ℝ) :
    (∑ x : Tor d L, f x) =
      ∑ x : Tor d L, if isAnchor m x = true then f x + f (stepT x (mdir m)) else 0 := by
  have hpart : (∑ x : Tor d L, f x) =
      (∑ x : Tor d L, if isAnchor m x = true then f x else 0) +
      (∑ x : Tor d L, if isAnchor m x = false then f x else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases isAnchor m x <;> simp
  rw [hpart]
  have hnon : (∑ x : Tor d L, if isAnchor m x = false then f x else 0) =
      ∑ x : Tor d L, if isAnchor m x = true then f (stepT x (mdir m)) else 0 := by
    let e : Tor d L ≃ Tor d L :=
      { toFun := fun x => stepT x (mdir m)
        invFun := fun x => prevT x (mdir m)
        left_inv := fun x => prevT_stepT x (mdir m)
        right_inv := fun x => stepT_prevT x (mdir m) }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    have hflip : isAnchor m (stepT x (mdir m)) = !(isAnchor m x) := by
      have hm : mate m (if isAnchor m x = true then x else prevT x (mdir m)) = _ := rfl
      have hfl := isAnchor_mate hL m x
      by_cases ha : isAnchor m x = true
      · simp [mate, ha] at hfl; simp [ha, hfl]
      · have hfa : isAnchor m x = false := Bool.eq_false_iff.mpr ha
        have hfl2 := isAnchor_mate hL m (stepT x (mdir m))
        have hprev : prevT (stepT x (mdir m)) (mdir m) = x := prevT_stepT x (mdir m)
        cases hb : isAnchor m (stepT x (mdir m))
        · exfalso
          simp [mate, hb, hprev, hfa] at hfl2
        · simp [hfa]
    change (if isAnchor m (stepT x (mdir m)) = false then f (stepT x (mdir m)) else 0) = _
    rw [hflip]
    cases isAnchor m x <;> simp
  rw [hnon, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases isAnchor m x <;> simp

set_option maxHeartbeats 700000 in
lemma rem_layer_energy (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    {s : Fin (numLayers d N)} (hjf : γ.RemJumpFreeRound P ω s)
    (k : Fin (2*d)) (u : Tor d L → ℝ) :
    let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
    let t := cycLayer s k.val
    let w := γ.remLayerMat β P ω t *ᵥ u
    normSqT u - normSqT w = 2 * pEdge β N * (1 - pEdge β N) * dirEdge B (layerM hd t) u ∧
    normSqT (w - u) = 2 * (pEdge β N) ^ 2 * dirEdge B (layerM hd t) u := by
  intro B t w
  let m := layerM hd t
  let p := pEdge β N
  have ht : t = ⟨s.val + k.val, by have := hjf.1; omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by have := hjf.1; omega))
  have hBk : γ.occAt t ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P t ω = B := by
    rw [ht]; exact γ.remBlocked_union_const_of_remJumpFree P hω hjf _ k.isLt
  have hno : ∀ a ∈ B, ω (Sum.inl (edgeSwOf hL hd t a)) = false := by
    rw [← hBk, ht]; exact hjf.2 hjf.1 k
  have hw : ∀ a, w a = if a ∉ B ∧ mate m a ∉ B then
      (1 - p)*u a + p*u (mate m a) else u a := by
    intro a
    have hcol : w a = ∑ z, γ.remLayerMat β P ω t z a * u z := by
      unfold w
      conv_lhs => rw [← γ.remLayerMat_symm]
      rfl
    rw [hcol]
    simp only [remLayerMat, hBk]
    by_cases h : a ∈ B ∨ mate m a ∈ B
    · have hf : ω (Sum.inl (edgeSwOf hL hd t a)) = false := by
        rcases h with h|h
        · exact hno _ h
        · rw [← edgeSwOf_mate]; exact hno _ h
      have hl : layerPerm hL hd ω t a = a := by simp [layerPerm,hf]
      have hh : ¬(a ∉ B ∧ mate m a ∉ B) := by tauto
      dsimp only [m] at h hh ⊢
      simp only [h, ite_true, hl, hh, ite_false, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
    · have hh : a ∉ B ∧ mate m a ∉ B := not_or.mp h
      dsimp only [m] at h hh ⊢
      simp only [h,ite_false,hh.1,hh.2,not_false_eq_true,and_self,ite_true]
      rw [← Finset.sum_subset (s₁ := {a,mate m a}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (mate_ne hL m a).symm]
        simp [m, p, mate_ne hL]
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [if_neg hz.1, if_neg hz.2]; simp
  change normSqT u - normSqT w = 2 * p * (1-p) * dirEdge B m u ∧
    normSqT (w-u) = 2 * p^2 * dirEdge B m u
  unfold normSqT dirEdge
  constructor
  · rw [← Finset.sum_sub_distrib, rem_anchor_sum hL m,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : isAnchor m a = true
    · have hm : mate m a = stepT a (mdir m) := by simp [mate,ha]
      simp only [ha,ite_true,true_and,← hm,hw a,hw (mate m a),mate_invol hL]
      by_cases h : a ∉ B ∧ mate m a ∉ B
      · simp only [if_pos h,if_pos h.symm]; ring
      · simp only [if_neg h,if_neg (mt And.symm h)]; ring
    · simp [ha]
  · rw [rem_anchor_sum hL m,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : isAnchor m a = true
    · have hm : mate m a = stepT a (mdir m) := by simp [mate,ha]
      simp only [ha,ite_true,true_and,← hm,Pi.sub_apply,hw a,hw (mate m a),mate_invol hL]
      by_cases h : a ∉ B ∧ mate m a ∉ B
      · simp only [if_pos h,if_pos h.symm]; ring
      · simp only [if_neg h,if_neg (mt And.symm h)]; ring
    · simp [ha]

set_option maxHeartbeats 700000 in
/-- One-round dissipation for `remSegMatSeq` (forward & backward) on a `RemJumpFreeRound`,
directly invoking `round_dissipation_abstract` from `DiscreteHeat`. -/
lemma one_round_dissipation_remSegMat (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    {s : Fin (numLayers d N)} (hjf : γ.RemJumpFreeRound P ω s) (v : Tor d L → ℝ) :
    let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT (γ.remSegMatSeq β P ω (cycLayer s) (2 * d) *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT ((γ.remSegMatSeq β P ω (cycLayer s) (2 * d))ᵀ *ᵥ v) := by
  intro B
  have hstep_drop := fun k u => (γ.rem_layer_energy β P hω hjf k u).1
  have hstep_sq := fun k u => (γ.rem_layer_energy β P hω hjf k u).2
  constructor
  · let u : Fin (2 * d + 1) → Tor d L → ℝ := fun k => γ.remSegMatSeq β P ω (cycLayer s) k.val *ᵥ v
    have hsucc : ∀ k : Fin (2*d), u k.succ =
        γ.remLayerMat β P ω (cycLayer s k.val) *ᵥ u k.castSucc := by
      intro k; unfold u; simp only [Fin.val_succ, Fin.val_castSucc, remSegMatSeq, Matrix.mulVec_mulVec]
    have hres := round_dissipation_abstract hL hd hβ hN_big B (roundLayerEquiv hd hN s) u
      (fun k => by rw [hsucc k]; exact (hstep_drop k (u k.castSucc)).ge)
      (fun k => by rw [hsucc k]; exact (hstep_sq k (u k.castSucc)).le)
    simpa [u, remSegMatSeq] using hres.1
  · let u : Fin (2 * d + 1) → Tor d L → ℝ := fun k =>
      (γ.remSegMatSeq β P ω (cycLayer (cycLayer s (2 * d - k.val))) k.val)ᵀ *ᵥ v
    have hu_step : ∀ k : Fin (2 * d), u k.succ =
        γ.remLayerMat β P ω (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc := fun k => by
      have hsub : 2 * d - (k.val + 1) = 2 * d - 1 - k.val := by omega
      have hnext : nextLayer (cycLayer s (2 * d - 1 - k.val)) = cycLayer s (2 * d - k.val) := by
        have h1 := cycLayer_succ s (2 * d - 1 - k.val)
        rw [show 2 * d - 1 - k.val + 1 = 2 * d - k.val by omega] at h1; exact h1.symm
      change (γ.remSegMatSeq β P ω (cycLayer (cycLayer s (2 * d - (k.val + 1)))) (k.val + 1))ᵀ *ᵥ v = _
      rw [hsub, γ.remSegMatSeq_shift_one, hnext, Matrix.transpose_mul, γ.remLayerMat_symm,
        ← Matrix.mulVec_mulVec]; rfl
    let perm : Fin (2 * d) ≃ Fin (2 * d) := (Equiv.ofBijective (fun k : Fin (2 * d) =>
      (⟨2 * d - 1 - k.val, by omega⟩ : Fin (2 * d))) ⟨fun a b h => by
        have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega),
      fun b => ⟨⟨2 * d - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩).trans
        (roundLayerEquiv hd hN s)
    have hres := round_dissipation_abstract hL hd hβ hN_big B perm u
      (fun k => by rw [hu_step k]; exact (hstep_drop ⟨2 * d - 1 - k.val, by omega⟩ (u k.castSucc)).ge)
      (fun k => by rw [hu_step k]; exact (hstep_sq ⟨2 * d - 1 - k.val, by omega⟩ (u k.castSucc)).le)
    have hu0 : u 0 = v := by simp [u, remSegMatSeq]
    have hu2d : u ⟨2 * d, by omega⟩ = (γ.remSegMatSeq β P ω (cycLayer s) (2 * d))ᵀ *ᵥ v := by
      dsimp only [u]; rw [Nat.sub_self, cycLayer_zero]
    rw [hu0, hu2d] at hres; exact hres.1

set_option maxHeartbeats 700000 in
/-- Probability bound on `¬ RemJumpFreeRound`: whenever a round `[s, s + 2*d)` has NO deterministic
`γ`-strand jumps (`∀ k < 2*d, ¬ γ.isJumpLayer (s + k)`), its failure probability is `≤ d * L^d * β / N`. -/
lemma remProb_not_remJumpFreeRound_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) {s : Fin (numLayers d N)} (hs : s.val + 2 * d ≤ numLayers d N)
    (hno_j : ∀ k : Fin (2 * d), ¬ γ.isJumpLayer ⟨s.val + k.val, by have := k.isLt; omega⟩) :
    γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω s) ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by
  let S_ed : Finset (EdgeSw d L N hd) := Finset.univ.filter (fun e =>
    s.val ≤ e.1.1.val ∧ e.1.1.val < s.val + 2 * d ∧ (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw)
  have hcov : ∀ ω : SwCfg d L N hd, γ.isRemCfg ω → ¬ γ.RemJumpFreeRound P ω s →
      ∃ e ∈ S_ed, ω (Sum.inl e) = true := by
    intro ω hω hnot
    unfold RemJumpFreeRound at hnot; push Not at hnot
    obtain ⟨_, k, hbad⟩ := hnot hs
    dsimp only at hbad; push Not at hbad
    obtain ⟨z, _, hzt⟩ := hbad
    set sk : Fin (numLayers d N) := ⟨s.val + k.val, by have := k.isLt; omega⟩
    set e := edgeSwOf hL hd sk z
    have hfree : (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw := by
      by_contra hnf
      simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, fixedSw,
        Finset.mem_union, Finset.mem_image, fixedEdges] at hnf
      rcases hnf with ⟨e', ⟨⟨a, s'⟩, hfe⟩, heq⟩ | ⟨_, _, hc⟩
      · have he' : γ.fixedEdgeOf a s' = e := hfe.trans (Sum.inl.inj heq)
        have hs' : s' = sk := layer_eq_of_edgeSw_eq he'
        subst hs'
        have hjb := hω.1 a sk
        rw [he'] at hjb
        have hjtrue : γ.jumpBit a sk = true := hjb.symm.trans (Bool.eq_true_of_not_eq_false hzt)
        exact hno_j k ⟨a, of_decide_eq_true hjtrue⟩
      · cases hc
    have hlay : e.1.1 = sk := by unfold e edgeSwOf; split_ifs <;> rfl
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlay]; dsimp [sk]; omega,
      by rw [hlay]; dsimp [sk]; have := k.isLt; omega, hfree⟩, Bool.eq_true_of_not_eq_false hzt⟩
  have hsingle : ∀ e ∈ S_ed, γ.remProb β q (fun ω => ω (Sum.inl e) = true) = pEdge β N := by
    intro e he
    have hfree : (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw := (Finset.mem_filter.mp he).2.2.2
    exact γ.remProb_free_eq β q (Sum.inl e) hfree
  have hcard_Sed : (S_ed.card : ℝ) ≤ (d : ℝ) * (L : ℝ) ^ d := by
    have hsub : S_ed ⊆ (Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d)).biUnion
        (fun s' => Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z)) := by
      intro e he
      have h1 := (Finset.mem_filter.mp he).2
      refine Finset.mem_biUnion.mpr ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2.1⟩,
        Finset.mem_image.mpr ⟨e.1.2, Finset.mem_univ _, ?_⟩⟩
      unfold edgeSwOf; simp [e.2]
    -- Each layer has `L^d / 2` anchors, and `2 * d` layers, so `card ≤ 2 * d * (L^d / 2) = d * L^d`:
    have hcard_lay : ∀ s' : Fin (numLayers d N),
        (Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z)).card * 2 ≤ L ^ d := by
      intro s'
      have hpair : ∀ e ∈ Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z),
          ((Finset.univ : Finset (Tor d L)).filter (fun z => edgeSwOf hL hd s' z = e)).card = 2 := by
        intro e he; rcases Finset.mem_image.mp he with ⟨z, _, rfl⟩
        have hfilt : (Finset.univ : Finset (Tor d L)).filter (fun w => edgeSwOf hL hd s' w = edgeSwOf hL hd s' z) =
            {z, mate (layerM hd s') z} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro heq
            exact (edgeSw_eq_cases heq).imp Eq.symm Eq.symm
          · rintro (rfl | rfl)
            · rfl
            · exact edgeSwOf_mate hL hd s' z
        rw [hfilt, Finset.card_pair (mate_ne hL (layerM hd s') z).symm]
      have htot := Finset.card_eq_sum_card_fiberwise (f := fun z : Tor d L => edgeSwOf hL hd s' z)
        (s := Finset.univ) (t := Finset.univ.image (fun z => edgeSwOf hL hd s' z))
        (fun z _ => Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, Finset.card_univ] at htot
      simp only [Tor, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
      exact htot.ge
    have hcard_s : (Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d)).card ≤ 2 * d := by
      have hinj : Set.InjOn (fun s' : Fin (numLayers d N) => s'.val - s.val)
          (Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d)) := by
        intro a ha b hb h; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at h; exact Fin.ext (by omega)
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card (t := Finset.range (2*d)) (fun n hn => ?_)).trans (by simp)
      rcases Finset.mem_image.mp hn with ⟨s', hs', rfl⟩
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hs').2; omega)
    have h2 : S_ed.card * 2 ≤ 2 * d * L ^ d := by
      calc S_ed.card * 2
          ≤ ((Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d)).biUnion
              (fun s' => Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z))).card * 2 :=
            Nat.mul_le_mul_right 2 (Finset.card_le_card hsub)
        _ ≤ (∑ s' ∈ Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d),
              (Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z)).card) * 2 :=
            Nat.mul_le_mul_right 2 Finset.card_biUnion_le
        _ = ∑ s' ∈ Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d),
              (Finset.univ.image (fun z : Tor d L => edgeSwOf hL hd s' z)).card * 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ _s' ∈ Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d), L ^ d :=
            Finset.sum_le_sum (fun s' _ => hcard_lay s')
        _ = (Finset.univ.filter (fun s' : Fin (numLayers d N) => s.val ≤ s'.val ∧ s'.val < s.val + 2 * d)).card * L ^ d := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * d) * L ^ d := Nat.mul_le_mul_right _ hcard_s
    have hnat : S_ed.card ≤ d * L ^ d := by rw [mul_assoc 2 d] at h2; omega
    exact_mod_cast hnat
  calc γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω s)
      ≤ ∑ e ∈ S_ed, γ.remProb β q (fun ω => ω (Sum.inl e) = true) := by
        unfold remProb; rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro ω _
        by_cases hrem : γ.isRemCfg ω
        · by_cases hnot : ¬ γ.RemJumpFreeRound P ω s
          · rw [if_pos hnot]
            obtain ⟨e₀, he₀, he₀t⟩ := hcov ω hrem hnot
            have hsng := Finset.single_le_sum
              (f := fun e => if ω (Sum.inl e) = true then γ.remMass β q ω else 0)
              (fun e _ => by split_ifs <;> first | exact le_rfl | exact γ.remMass_nonneg hβ hq0 hq1 ω) he₀
            rw [if_pos he₀t] at hsng
            refine hsng.trans_eq (Finset.sum_congr rfl ?_)
            intro e _
            exact ite_eq_ite_of_iff Iff.rfl (fun _ => rfl) (fun _ => rfl)



          · rw [if_neg hnot]
            exact Finset.sum_nonneg (fun e _ => by split_ifs <;> first | exact le_rfl | exact γ.remMass_nonneg hβ hq0 hq1 ω)
        · simp [remMass, hrem]
    _ = (S_ed.card : ℝ) * pEdge β N := by rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) * (L : ℝ) ^ d) * (β / (N : ℝ)) :=
        mul_le_mul hcard_Sed pEdge_le_div (pEdge_pos hβ hN).le (by positivity)
    _ = (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by ring

end GoodTraj
end
end TothOCW
