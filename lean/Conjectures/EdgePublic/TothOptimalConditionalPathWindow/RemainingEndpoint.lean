import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingDissipation

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- The last edge of a blocked strand cannot arrive at the input of the
seam wire. That wire either meets a soft pin or goes to the test pin. -/
lemma last_layer_blocked_zero (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) {P : Finset (VNet d L N)} (hp : P = γ.step1BasePins)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (s : Fin (numLayers d N)) (hs : s.val + 1 = numLayers d N)
    (z : Tor d L) (hz : z ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω) :
    γ.remLayerMat β P ω s x z = 0 := by
  have hne : x ≠ layerPerm hL hd ω s z := by
    intro heq
    rcases mem_union.mp hz with h | h
    · obtain ⟨a, _, rfl⟩ := mem_image.mp h
      apply γ.x_not_mem_occBefore
      apply mem_image.mpr
      refine ⟨a, mem_univ _, ?_⟩
      refine Eq.trans ?_ heq.symm
      rw [γ.realizes_layerPerm hω.1]
      exact congrArg (γ.pos a) (Fin.ext hs.symm)
    · have hblk := (mem_filter.mp (mem_filter.mp h).2).2
      have hstep : remNetPerm hL hd hN (Equiv.swap x y) ω (Sum.inl (s,z)) = Sum.inr (y,false) := by
        change remBasePerm hd hN (Equiv.swap x y) (Sum.inl (s, layerPerm hL hd ω s z)) = _
        rw [← heq]
        simp [remBasePerm, hs]
      apply hblk 2
      rw [Function.iterate_succ_apply', Function.iterate_one, hstep, remNetPerm_from_seam_false, hp]
      split
      · exact mem_union_left _ (mem_image.mpr ⟨y, mem_univ _, rfl⟩)
      · exact mem_union_right _ (mem_singleton_self _)
  simp only [remLayerMat, hz, true_or, ite_true, hne, ite_false]

set_option maxHeartbeats 700000 in
lemma box_entry_zero_of_blocked_start (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) {k : ℕ} (hk : s.val + k < numLayers d N)
    (v w : Tor d L) (hv : v ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω)
    (hw : w ∉ γ.occAt ⟨s.val + k, hk⟩ ∪
      remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hk⟩ ω) :
    γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k w v = 0 := by
  have h := γ.remSegBoxSeq_transpose_mulVec_zero_on_B β P hω x₀ A hk (etaT {w})
    (fun z hz => by simp [etaT, show z ≠ w from fun he => hw (he ▸ hz)]) v hv
  simpa [Matrix.mulVec, dotProduct, etaT] using h

set_option maxHeartbeats 700000 in
lemma box_entry_zero_to_seam (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) {P : Finset (VNet d L N)} (hp : P = γ.step1BasePins)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) {k : ℕ} (hk : s.val + k = numLayers d N)
    (v : Tor d L) (hv : v ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω) :
    γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k x v = 0 := by
  cases k with
  | zero => have := s.isLt; omega
  | succ k =>
    have hk' : s.val + k < numLayers d N := by omega
    have hc : cycLayer s k = ⟨s.val + k, hk'⟩ := Fin.ext (Nat.mod_eq_of_lt hk')
    rw [remSegBoxSeq, Matrix.mul_apply]
    apply sum_eq_zero
    intro w _
    by_cases hw : w ∈ γ.occAt ⟨s.val + k, hk'⟩ ∪
        remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hk'⟩ ω
    · have hzero := γ.last_layer_blocked_zero β hp hω ⟨s.val + k, hk'⟩ (by dsimp; omega) w hw
      simp [remLayerBox, hc, hzero]
    · rw [γ.box_entry_zero_of_blocked_start β P hω x₀ A s hk' v w hv hw, mul_zero]

set_option maxHeartbeats 700000 in
/-- A pointwise estimate up to an interior slice propagates across the
remaining layers since the confined kernel has row sums at most one. -/
lemma box_entry_continue_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) {k : ℕ} (hk : s.val + k < numLayers d N)
    (k' : ℕ) (v : Tor d L) (hv : v ∈ boxT x₀ A)
    (hnv : v ∉ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω)
    {C : ℝ} (hc : 0 ≤ C)
    (hpt : ∀ w ∈ boxT x₀ A, w ∉ γ.occAt ⟨s.val + k, hk⟩ ∪
      remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hk⟩ ω →
      γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k w v ≤ C) (z : Tor d L) :
    γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (k + k') z v ≤ C := by
  have hpt' : ∀ w, γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k w v ≤ C := by
    intro w
    by_cases hw : w ∈ boxT x₀ A
    · by_cases hn : w ∈ γ.occAt ⟨s.val + k, hk⟩ ∪
          remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hk⟩ ω
      · have h := γ.remSegBoxSeq_mulVec_zero_on_B β P hω x₀ A (s := s) (k := k) hk.le
          (etaT {v}) (fun a ha => by simp [etaT, show a ≠ v from fun h => hnv (h ▸ ha)]) hk w hn
        apply le_trans _ hc
        exact le_of_eq (by simpa [Matrix.mulVec, dotProduct, etaT] using h)
      · exact hpt w hw hn
    · have h := (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A (cycLayer s) k (etaT {v})
        (fun a ha => by simp [etaT, show a ≠ v from fun h => ha (h.symm ▸ hv)])).2 w hw
      apply le_trans _ hc
      exact le_of_eq (by simpa [Matrix.mulVec, dotProduct, etaT] using h)
  rw [γ.remSegBoxSeq_add, Matrix.mul_apply]
  have hbox := γ.remSegBoxSeq_nonneg_and_le hβ P ω x₀ A (cycLayer (cycLayer s k)) k'
  have hrow := (γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer (cycLayer s k)) k').2.1 z
  calc
    _ ≤ ∑ w, γ.remSegMatSeq β P ω (cycLayer (cycLayer s k)) k' z w * C := by
      apply sum_le_sum
      intro w _
      exact (mul_le_mul_of_nonneg_left (hpt' w) (hbox.1 z w)).trans
        (mul_le_mul_of_nonneg_right (hbox.2 z w) hc)
    _ = C := by rw [← sum_mul, hrow, one_mul]

end GoodTraj
end
end TothOCW
