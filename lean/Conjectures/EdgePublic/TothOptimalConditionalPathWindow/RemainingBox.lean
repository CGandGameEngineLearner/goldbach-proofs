import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRounds

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 4: Box-Killed Propagation & Pointwise Nash Decay for `remSegBoxSeq` -/

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_add (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (m k : ℕ) :
    γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (m + k) =
      γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s m)) k *
      γ.remSegBoxSeq β P ω x₀ A (cycLayer s) m := by
  induction k with
  | zero => simp [remSegBoxSeq]
  | succ k ih =>
    rw [← Nat.add_assoc]; simp only [remSegBoxSeq, ih, Matrix.mul_assoc]
    congr 2; apply Fin.ext; simp [cycLayer, Nat.add_assoc]

set_option maxHeartbeats 700000 in
lemma remLayerBox_symm (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) :
    (γ.remLayerBox β P ω x₀ A s)ᵀ = γ.remLayerBox β P ω x₀ A s := by
  ext v u; simp only [Matrix.transpose_apply, remLayerBox]
  exact ite_eq_ite_of_iff and_comm
    (fun _ => congrFun (congrFun (γ.remLayerMat_symm β P ω s) v) u) (fun _ => rfl)

set_option maxHeartbeats 700000 in
lemma remLayerBox_nonneg (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (v u : Tor d L) :
    0 ≤ γ.remLayerBox β P ω x₀ A s v u := by
  unfold remLayerBox; split_ifs
  · exact (γ.remLayerMat_doubly_stoch hβ P ω s).1 v u
  · exact le_rfl

set_option maxHeartbeats 700000 in
lemma remLayerBox_le_remLayerMat (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (v u : Tor d L) :
    γ.remLayerBox β P ω x₀ A s v u ≤ γ.remLayerMat β P ω s v u := by
  unfold remLayerBox; split_ifs
  · exact le_rfl
  · exact (γ.remLayerMat_doubly_stoch hβ P ω s).1 v u

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_nonneg_and_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) :
    (∀ v u, 0 ≤ γ.remSegBoxSeq β P ω x₀ A lay k v u) ∧
    (∀ v u, γ.remSegBoxSeq β P ω x₀ A lay k v u ≤ γ.remSegMatSeq β P ω lay k v u) := by
  induction k with
  | zero =>
    refine ⟨fun v u => by simp [remSegBoxSeq, Matrix.one_apply]; split_ifs <;> norm_num,
      fun v u => by simp [remSegBoxSeq, remSegMatSeq]⟩
  | succ k ih =>
    refine ⟨fun v u => Finset.sum_nonneg (fun w _ => mul_nonneg (γ.remLayerBox_nonneg hβ P ω x₀ A _ v w) (ih.1 w u)),
      fun v u => Finset.sum_le_sum (fun w _ => mul_le_mul (γ.remLayerBox_le_remLayerMat hβ P ω x₀ A _ v w)
        (ih.2 w u) (ih.1 w u) ((γ.remLayerMat_doubly_stoch hβ P ω _).1 v w))⟩

set_option maxHeartbeats 700000 in
lemma remLayerBox_mulVec_of_supp (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (v : Tor d L → ℝ) (hv : ∀ z, z ∉ boxT x₀ A → v z = 0) (w : Tor d L) :
    (γ.remLayerBox β P ω x₀ A s *ᵥ v) w =
      if w ∈ boxT x₀ A then (γ.remLayerMat β P ω s *ᵥ v) w else 0 := by
  simp only [Matrix.mulVec, dotProduct, remLayerBox]
  by_cases hw : w ∈ boxT x₀ A
  · simp only [hw, true_and, ite_true]
    apply Finset.sum_congr rfl; intro z _
    by_cases hz : z ∈ boxT x₀ A <;> simp [hz, hv z]
  · simp only [hw, false_and, ite_false, zero_mul, Finset.sum_const_zero]

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) (hv : ∀ z, z ∉ boxT x₀ A → v z = 0) :
    normSqT (γ.remSegBoxSeq β P ω x₀ A lay k *ᵥ v) ≤ normSqT v ∧
    (∀ z, z ∉ boxT x₀ A → (γ.remSegBoxSeq β P ω x₀ A lay k *ᵥ v) z = 0) := by
  induction k with
  | zero => simp [remSegBoxSeq]; exact hv
  | succ k ih =>
    simp only [remSegBoxSeq, ← Matrix.mulVec_mulVec]
    have hsupp : ∀ z, z ∉ boxT x₀ A → (γ.remLayerBox β P ω x₀ A (lay k) *ᵥ (γ.remSegBoxSeq β P ω x₀ A lay k *ᵥ v)) z = 0 :=
      fun z hz => by rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ ih.2 z]; simp [hz]
    refine ⟨?_, hsupp⟩
    have hle : normSqT (γ.remLayerBox β P ω x₀ A (lay k) *ᵥ (γ.remSegBoxSeq β P ω x₀ A lay k *ᵥ v)) ≤
        normSqT (γ.remLayerMat β P ω (lay k) *ᵥ (γ.remSegBoxSeq β P ω x₀ A lay k *ᵥ v)) := by
      unfold normSqT; apply Finset.sum_le_sum; intro w _
      rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ ih.2 w]
      split_ifs <;> [exact le_rfl; exact by rw [zero_pow two_ne_zero]; exact sq_nonneg _]
    exact hle.trans ((γ.remLayerMat_normSq_le hβ P ω (lay k) _).trans ih.1)

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_transpose_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) (hv : ∀ z, z ∉ boxT x₀ A → v z = 0) :
    normSqT ((γ.remSegBoxSeq β P ω x₀ A lay k)ᵀ *ᵥ v) ≤ normSqT v ∧
    (∀ z, z ∉ boxT x₀ A → ((γ.remSegBoxSeq β P ω x₀ A lay k)ᵀ *ᵥ v) z = 0) := by
  induction k generalizing v with
  | zero => simp [remSegBoxSeq]; exact hv
  | succ k ih =>
    simp only [remSegBoxSeq, Matrix.transpose_mul, γ.remLayerBox_symm, ← Matrix.mulVec_mulVec]
    have hw_supp : ∀ z, z ∉ boxT x₀ A → (γ.remLayerBox β P ω x₀ A (lay k) *ᵥ v) z = 0 :=
      fun z hz => by rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ hv z]; simp [hz]
    have hih := ih _ hw_supp
    have hle : normSqT (γ.remLayerBox β P ω x₀ A (lay k) *ᵥ v) ≤
        normSqT (γ.remLayerMat β P ω (lay k) *ᵥ v) := by
      unfold normSqT; apply Finset.sum_le_sum; intro w _
      rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ hv w]
      split_ifs <;> [exact le_rfl; exact by rw [zero_pow two_ne_zero]; exact sq_nonneg _]
    exact ⟨hih.1.trans (hle.trans (γ.remLayerMat_normSq_le hβ P ω (lay k) v)), hih.2⟩

set_option maxHeartbeats 700000 in
/-- Interior block-diagonality of `remLayerMat` on `B_s = occAt s ∪ remBlockedAtLayer P s ω`
whenever `s.val + 1 < numLayers d N` (not crossing the seam). -/
lemma remLayerMat_block_diag_inner (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    {s : Fin (numLayers d N)} (hs : s.val + 1 < numLayers d N) (v u : Tor d L)
    (hdiff : (v ∈ γ.occAt (nextLayer s) ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P (nextLayer s) ω) ≠
             (u ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω)) :
    γ.remLayerMat β P ω s v u = 0 := by
  have hnext : nextLayer s = ⟨s.val + 1, hs⟩ := by simp [nextLayer, hs]
  have hlp_iff : ∀ w, layerPerm hL hd ω s w ∈ γ.occAt (nextLayer s) ∪
      remBlockedAtLayer hL hd hN (Equiv.swap x y) P (nextLayer s) ω ↔
      w ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω := by
    intro w
    have hocc : layerPerm hL hd ω s w ∈ γ.occAt (nextLayer s) ↔ w ∈ γ.occAt s := by
      simp only [occAt, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        have hstep := γ.realizes_layerPerm hω.1 a s
        have hpos : γ.pos a (nextLayer s).castSucc = γ.pos a s.succ := congrArg (γ.pos a) (Fin.ext (by simp [hnext]))
        rw [hpos, ← hstep] at ha
        exact ⟨a, (layerPerm hL hd ω s).injective ha⟩
      · rintro ⟨a, rfl⟩
        have hstep := γ.realizes_layerPerm hω.1 a s
        have hpos : γ.pos a (nextLayer s).castSucc = γ.pos a s.succ := congrArg (γ.pos a) (Fin.ext (by simp [hnext]))
        exact ⟨a, by rw [hpos, hstep]⟩
    have hblk : layerPerm hL hd ω s w ∈ remBlockedAtLayer hL hd hN (Equiv.swap x y) P (nextLayer s) ω ↔
        w ∈ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω := by
      simp only [remBlockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnet : remNetPerm hL hd hN (Equiv.swap x y) ω (Sum.inl (s, w)) =
          Sum.inl (nextLayer s, layerPerm hL hd ω s w) := by
        change remBasePerm hd hN (Equiv.swap x y) (Sum.inl (s, layerPerm hL hd ω s w)) = _
        simp [remBasePerm, hs, hnext]
      rw [← hnet]
      exact (remBlockedSet_inv hL hd hN (Equiv.swap x y) P ω (Sum.inl (s, w)))
    simp only [Finset.mem_union, hocc, hblk]
  unfold remLayerMat
  set Bs := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
  set Bnext := γ.occAt (nextLayer s) ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P (nextLayer s) ω
  by_cases huB : u ∈ Bs ∨ mate (layerM hd s) u ∈ Bs
  · simp only [huB, ite_true]
    have hne : v ≠ layerPerm hL hd ω s u := fun h => hdiff (by rw [h]; exact propext (hlp_iff u))
    simp [hne]
  · simp only [huB, ite_false]; push Not at huB
    have hne1 : v ≠ u := fun h => by
      subst u
      have hvu : v ∈ Bnext := by by_contra hn; exact hdiff (by simp [hn, huB.1])
      -- Wait: if `u ∉ Bs` and `mate u ∉ Bs`, then `layerPerm ω s u ∈ {u, mate u}` is NOT in `Bs`,
      -- and similarly `layerPerm ω s (mate u) ∈ {u, mate u}` is NOT in `Bs`, so NEITHER `u` nor `mate u` is in `Bnext`!
      have hpre := (hlp_iff (layerPerm hL hd ω s v)).mp (by rwa [layerPerm_involutive])
      rcases layerPerm_eq_self_or_mate hL hd ω s v with heq | heq <;> rw [heq] at hpre
      · exact huB.1 hpre
      · exact huB.2 hpre
    have hne2 : v ≠ mate (layerM hd s) u := fun h => by
      subst v
      have hvu : mate (layerM hd s) u ∈ Bnext := by by_contra hn; exact hdiff (by simp [hn, huB.1])
      have hpre := (hlp_iff (layerPerm hL hd ω s (mate (layerM hd s) u))).mp (by rwa [layerPerm_involutive])
      rcases layerPerm_eq_self_or_mate hL hd ω s (mate (layerM hd s) u) with heq | heq <;> rw [heq] at hpre
      · exact huB.2 hpre
      · rw [mate_invol hL] at hpre; exact huB.1 hpre
    simp [hne1, hne2]

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_mulVec_zero_on_B (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) {s : Fin (numLayers d N)} {k : ℕ} (hk : s.val + k ≤ numLayers d N)
    (v : Tor d L → ℝ)
    (hv : ∀ z ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω, v z = 0) :
    ∀ (hklt : s.val + k < numLayers d N),
      ∀ z ∈ γ.occAt ⟨s.val + k, hklt⟩ ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hklt⟩ ω,
        (γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k *ᵥ v) z = 0 := by
  induction k with
  | zero => intro hklt z hz; simp only [remSegBoxSeq, Matrix.one_mulVec]; exact hv z (by convert hz using 2)
  | succ k ih =>
    intro hklt z hz
    rw [remSegBoxSeq, ← Matrix.mulVec_mulVec]
    change (∑ u, γ.remLayerBox β P ω x₀ A (cycLayer s k) z u * (γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k *ᵥ v) u) = 0
    apply Finset.sum_eq_zero; intro u _
    have hcy : cycLayer s k = ⟨s.val + k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hnx : nextLayer (cycLayer s k) = ⟨s.val + (k + 1), hklt⟩ := by
      rw [hcy]; simp [nextLayer, show s.val + k + 1 < numLayers d N by omega]; omega
    by_cases hu : u ∈ γ.occAt ⟨s.val + k, by omega⟩ ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, by omega⟩ ω
    · rw [ih (by omega) (by omega) u hu, mul_zero]
    · have h0 : γ.remLayerMat β P ω (cycLayer s k) z u = 0 :=
        γ.remLayerMat_block_diag_inner β P hω (by rw [hcy]; dsimp; omega) z u (by rw [hnx, hcy]; simp [hz, hu])
      unfold remLayerBox; split_ifs <;> simp [h0]

set_option maxHeartbeats 700000 in
lemma remSegBoxSeq_transpose_mulVec_zero_on_B (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) {s : Fin (numLayers d N)} {k : ℕ} (hk : s.val + k < numLayers d N)
    (v : Tor d L → ℝ)
    (hv : ∀ z ∈ γ.occAt ⟨s.val + k, hk⟩ ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + k, hk⟩ ω, v z = 0) :
    ∀ z ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω,
      ((γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k)ᵀ *ᵥ v) z = 0 := by
  induction k generalizing v with
  | zero => intro z hz; simp only [remSegBoxSeq, Matrix.transpose_one, Matrix.one_mulVec]; exact hv z (by convert hz using 2)
  | succ k ih =>
    intro z hz
    simp only [remSegBoxSeq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    apply ih (by omega) _ _ z hz
    intro u hu
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    apply Finset.sum_eq_zero; intro w _
    have hcy : cycLayer s k = ⟨s.val + k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hnx : nextLayer (cycLayer s k) = ⟨s.val + (k + 1), hk⟩ := by
      rw [hcy]; simp [nextLayer, show s.val + k + 1 < numLayers d N by omega]; omega
    by_cases hw : w ∈ γ.occAt ⟨s.val + (k + 1), hk⟩ ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P ⟨s.val + (k + 1), hk⟩ ω
    · rw [hv w hw, mul_zero]
    · have h0 : γ.remLayerMat β P ω (cycLayer s k) w u = 0 :=
        γ.remLayerMat_block_diag_inner β P hω (by rw [hcy]; dsimp; omega) w u (by rw [hnx, hcy]; simp [hw, hu])
      unfold remLayerBox; split_ifs <;> simp [h0]

set_option maxHeartbeats 700000 in
/-- 1-round box-killed dissipation for `remSegBoxSeq` (forward & backward) on a `RemJumpFreeRound`. -/
lemma one_round_dissipation_remSegBox (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (x₀ : Fin d → ℤ) (A : ℝ) {s : Fin (numLayers d N)} (hjf : γ.RemJumpFreeRound P ω s)
    (v : Tor d L → ℝ) (hv_supp : ∀ z, z ∉ boxT x₀ A → v z = 0) :
    let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT (γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (2 * d) *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT ((γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (2 * d))ᵀ *ᵥ v) := by
  intro B
  have hconst := γ.remBlocked_union_const_of_remJumpFree P hω hjf
  have hcyc_eq : ∀ (k : ℕ) (hk : k < 2 * d), cycLayer s k = ⟨s.val + k, by have := hjf.1; omega⟩ :=
    fun k hk => Fin.ext (Nat.mod_eq_of_lt (by have := hjf.1; omega))
  -- Reuse exact layerwise drop + step-sq identities for `remLayerMat` from `one_round_dissipation_remSegMat`:
  have hstep_drop_box : ∀ (k : Fin (2 * d)) (u : Tor d L → ℝ),
      (∀ z, z ∉ boxT x₀ A → u z = 0) →
      normSqT u - normSqT (γ.remLayerBox β P ω x₀ A (cycLayer s k.val) *ᵥ u) ≥
        2 * pEdge β N * (1 - pEdge β N) * dirEdge B (layerM hd (cycLayer s k.val)) u ∧
      normSqT (γ.remLayerBox β P ω x₀ A (cycLayer s k.val) *ᵥ u - u) ≤
        2 * (pEdge β N) ^ 2 * dirEdge B (layerM hd (cycLayer s k.val)) u := by
    intro k u hu_supp
    obtain ⟨hdrop_mat,hsq_mat⟩ := γ.rem_layer_energy β P hω hjf k u
    have hle_norm : normSqT (γ.remLayerBox β P ω x₀ A (cycLayer s k.val) *ᵥ u) ≤
        normSqT (γ.remLayerMat β P ω (cycLayer s k.val) *ᵥ u) := by
      unfold normSqT; apply Finset.sum_le_sum; intro w _
      rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ hu_supp w]
      split_ifs <;> [exact le_rfl; exact by rw [zero_pow two_ne_zero]; exact sq_nonneg _]
    have hle_step : normSqT (γ.remLayerBox β P ω x₀ A (cycLayer s k.val) *ᵥ u - u) ≤
        normSqT (γ.remLayerMat β P ω (cycLayer s k.val) *ᵥ u - u) := by
      unfold normSqT; apply Finset.sum_le_sum; intro w _; simp only [Pi.sub_apply]
      rw [γ.remLayerBox_mulVec_of_supp β P ω x₀ A _ _ hu_supp w]
      by_cases hw : w ∈ boxT x₀ A
      · simp [hw]
      · simp [hw, hu_supp w hw]; positivity
    exact ⟨hdrop_mat.ge.trans (sub_le_sub_left hle_norm _), hle_step.trans_eq hsq_mat⟩
  constructor
  · let u : Fin (2 * d + 1) → Tor d L → ℝ := fun k => γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k.val *ᵥ v
    have hsucc : ∀ k : Fin (2*d), u k.succ =
        γ.remLayerBox β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc := by
      intro k; unfold u; simp only [Fin.val_succ, Fin.val_castSucc, remSegBoxSeq, Matrix.mulVec_mulVec]
    have hres := round_dissipation_abstract hL hd hβ hN_big B (roundLayerEquiv hd hN s) u
      (fun k => by rw [hsucc k]; exact (hstep_drop_box k (u k.castSucc) (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ k.val v hv_supp).2).1)
      (fun k => by rw [hsucc k]; exact (hstep_drop_box k (u k.castSucc) (γ.remSegBoxSeq_normSq_le hβ P ω x₀ A _ k.val v hv_supp).2).2)
    simpa [u, remSegBoxSeq] using hres.1
  · let u : Fin (2 * d + 1) → Tor d L → ℝ := fun k =>
      (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s (2 * d - k.val))) k.val)ᵀ *ᵥ v
    have hu_step : ∀ k : Fin (2 * d), u k.succ =
        γ.remLayerBox β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc := fun k => by
      have hsub : 2 * d - (k.val + 1) = 2 * d - 1 - k.val := by omega
      have hnx : cycLayer (cycLayer s (2 * d - 1 - k.val)) 1 = cycLayer s (2 * d - k.val) := by
        apply Fin.ext; simp only [cycLayer]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hsh : γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s (2 * d - 1 - k.val))) (k.val + 1) =
          γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s (2 * d - k.val))) k.val *
          γ.remLayerBox β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) := by
        have h1 := γ.remSegBoxSeq_add β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) 1 k.val
        rw [Nat.add_comm 1 k.val] at h1; rw [h1, hnx]; simp [remSegBoxSeq, cycLayer_zero]
      change (γ.remSegBoxSeq β P ω x₀ A (cycLayer (cycLayer s (2 * d - (k.val + 1)))) (k.val + 1))ᵀ *ᵥ v = _
      rw [hsub, hsh, Matrix.transpose_mul, γ.remLayerBox_symm, ← Matrix.mulVec_mulVec]; rfl
    have hu_supp : ∀ k : Fin (2 * d + 1), ∀ z, z ∉ boxT x₀ A → u k z = 0 := fun k =>
      (γ.remSegBoxSeq_transpose_normSq_le hβ P ω x₀ A _ k.val v hv_supp).2
    let perm : Fin (2 * d) ≃ Fin (2 * d) := (Equiv.ofBijective (fun k : Fin (2 * d) =>
      (⟨2 * d - 1 - k.val, by omega⟩ : Fin (2 * d))) ⟨fun a b h => by
        have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega),
      fun b => ⟨⟨2 * d - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩).trans
        (roundLayerEquiv hd hN s)
    have hres := round_dissipation_abstract hL hd hβ hN_big B perm u
      (fun k => by rw [hu_step k]; exact (hstep_drop_box ⟨2 * d - 1 - k.val, by omega⟩ (u k.castSucc) (hu_supp k.castSucc)).1)
      (fun k => by rw [hu_step k]; exact (hstep_drop_box ⟨2 * d - 1 - k.val, by omega⟩ (u k.castSucc) (hu_supp k.castSucc)).2)
    have hu0 : u 0 = v := by simp [u, remSegBoxSeq]
    have hu2d : u ⟨2 * d, by omega⟩ = (γ.remSegBoxSeq β P ω x₀ A (cycLayer s) (2 * d))ᵀ *ᵥ v := by
      dsimp only [u]; rw [Nat.sub_self, cycLayer_zero]
    rw [hu0, hu2d] at hres; exact hres.1

end GoodTraj
end
end TothOCW
