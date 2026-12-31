import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutFlow
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingEndpoint

namespace TothOCW.GoodTraj
noncomputable section
open Finset Matrix
open scoped Classical Matrix

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q A : ℝ}
  (γ : GoodTraj d L N j hL hd hN x y M K)

set_option maxHeartbeats 500000 in
lemma second_exit (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (u : Tor d L) (hA : 0 ≤ A)
    (s : Fin (numLayers d N)) {k : ℕ} (hk : s.val + k < numLayers d N) :
    γ.remExp β q (fun ω => ∑ v, (γ.remSegMatSeq β P ω (cycLayer s) k v u -
      γ.remSegBoxSeq β P ω (liftT 0 u) A (cycLayer s) k v u)) ≤
      (2 : ℝ)^K * Real.exp (4 * (d:ℝ) * Real.exp 1 * β + (K:ℝ) - A) := by
  have h := γ.cut_exit_forward hβ hq0 hq1 P u hA s (k := k) (by omega)
  simp_rw [γ.cutMat_inner β q P _ hk, γ.cutBox_inner β q P _ _ _ hk] at h
  exact h

set_option maxHeartbeats 500000 in
lemma second_direct (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (hA : 0 ≤ A)
    (s : Fin (numLayers d N)) {k t : ℕ} (hk : s.val + k < numLayers d N)
    (hfull : k + t = 2*d*N)
    (G : SwCfg d L N hd → Prop) {bad c : ℝ} (hc : 0 ≤ c)
    (hbad : γ.remProb β q (fun ω => ¬ G ω) ≤ bad)
    (hpeak : ∀ ω, γ.isRemCfg ω → G ω → ∀ v,
      γ.remSegBoxSeq β P ω (liftT 0 y) A (cycLayer s) k v y ≤ c) :
    γ.remExp β q (fun ω => ipT ((γ.remSeamMat false q *
      γ.remSegMatSeq β P ω (cycLayer s) (2*d*N)) *ᵥ etaT {y}) (etaT {y})) ≤
      (2 : ℝ)^K * Real.exp (4 * (d:ℝ) * Real.exp 1 * β + (K:ℝ) - A) + bad + c := by
  let C := fun ω => γ.remSegMatSeq β P ω (cycLayer s) k
  let B := fun ω => γ.remSegBoxSeq β P ω (liftT 0 y) A (cycLayer s) k
  have hexit := γ.second_exit hβ hq0 hq1 P y hA s hk
  have hconst : γ.remExp β q (fun _ => c) = c := by
    unfold remExp
    rw [← Finset.sum_mul,γ.sum_remMass_eq_one,one_mul]
  refine le_trans (b := γ.remExp β q (fun ω =>
      (∑ v, (C ω v y - B ω v y)) + (if ¬ G ω then (1 : ℝ) else 0) + c)) ?_ ?_
  · apply γ.remExp_mono hβ hq0 hq1
    intro ω hω
    let T := γ.remSegMatSeq β P ω (cycLayer s) (2*d*N)
    let Z := γ.remSegMatSeq β P ω (cycLayer (cycLayer s k)) t
    have hT := γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer s) (2*d*N)
    have hZ := γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer (cycLayer s k)) t
    have he : ipT ((γ.remSeamMat false q * T) *ᵥ etaT {y}) (etaT {y}) = T x y * (1-q) := by
      rw [← Matrix.mulVec_mulVec, ipT_mulVec]
      unfold ipT
      simp_rw [γ.remSeamMat_false_transpose_mulVec_single_y]
      rw [Finset.sum_eq_single x]
      · simp [Matrix.mulVec, dotProduct, etaT]
      · intro z _ hz
        simp [hz]
      · exact fun h => absurd (mem_univ x) h
    refine he.le.trans ((mul_le_of_le_one_right (hT.1 x y) (sub_le_self 1 hq0)).trans ?_)
    have hdif (v) : 0 ≤ C ω v y - B ω v y :=
      sub_nonneg.mpr ((γ.remSegBoxSeq_nonneg_and_le hβ P ω (liftT 0 y) A (cycLayer s) k).2 v y)
    by_cases hg : G ω
    · rw [ite_eq_right (not_not.mpr hg), add_zero]
      have hsplit : T = Z * C ω := by
        unfold T
        rw [← hfull,γ.remSegMatSeq_add]
      change T x y ≤ _
      rw [hsplit, Matrix.mul_apply]
      calc
        _ ≤ ∑ v, ((C ω v y - B ω v y) + Z x v * c) := by
          apply Finset.sum_le_sum
          intro v _
          have hZ1 : Z x v ≤ 1 :=
            (Finset.single_le_sum (fun z _ => hZ.1 x z) (mem_univ v)).trans_eq (hZ.2.1 x)
          have h1 := mul_le_of_le_one_left (hdif v) hZ1
          have h2 := mul_le_mul_of_nonneg_left (hpeak ω hω hg v) (show 0 ≤ Z x v from hZ.1 x v)
          change Z x v * B ω v y ≤ _ at h2
          linarith only [h1,h2]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ v, Z x v = 1 from hZ.2.1 x, one_mul]
    · rw [ite_eq_left hg]
      have h1 : T x y ≤ 1 :=
        (Finset.single_le_sum (fun z _ => hT.1 z y) (mem_univ x)).trans_eq (hT.2.2 y)
      exact h1.trans (by have h := Finset.sum_nonneg (s := univ) (fun z _ => hdif z); linarith only [h,hc])
  · rw [γ.remExp_add, γ.remExp_add, γ.remExp_indicator_eq_remProb, hconst]
    exact sum_mono_pair (sum_mono_pair hexit hbad) le_rfl


set_option maxHeartbeats 500000 in
private lemma selected_dir_sum {m n : ℕ} {β D T : ℝ} (hβ : 0 < β) (hn : 0 < n)
    (emb : Fin m → Fin n) (hinj : Function.Injective emb)
    {f : Fin n → ℝ} {g : Fin m → ℝ}
    (hs : β / (2 * (n : ℝ)) * ∑ i, f i ≤ T) (ht : T ≤ 2 * D)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i = f (emb i)) :
    ∑ i, g i ≤ 4 * (n : ℝ) / β * D := by
  have hs' : ∑ i, g i ≤ ∑ i, f i := by
    simp_rw [hg]
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ (show 0 < β / (2 * (n : ℝ)) by positivity)
  refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ((hs.trans ht).trans_eq ?_)
  field_simp
  ring

set_option maxHeartbeats 500000 in
def secondDir (β q : ℝ) (P : Finset (VNet d L N)) (s : Fin (numLayers d N))
    (g : SwCfg d L N hd → Tor d L → ℝ) (back : Bool) (r : ℕ) (ω : SwCfg d L N hd) : ℝ :=
  if back then
    if γ.RemJumpFreeRound P ω (cycLayer s (2*d*r)) then
      dirAll (γ.cutObstacles P ω (cycLayer s (2*d*r)))
        (γ.remSegMatSeq β P ω (cycLayer s) (2*d*r) *ᵥ g ω)
    else 0
  else
    if γ.RemJumpFreeRound P ω (cycLayer s (2*d*(N-1-(N-r)))) then
      dirAll (γ.cutObstacles P ω (cycLayer s (2*d*(N-1-(N-r)))))
        ((γ.remSegMatSeq β P ω (cycLayer (cycLayer s (2*d*r))) (2*d*(N-r)))ᵀ *ᵥ
          ((γ.remSeamMat false q)ᵀ *ᵥ g ω))
    else 0

set_option maxHeartbeats 500000 in
lemma second_sum {M3 : ℕ} (hM3_pos : 0 < M3) (h3M3 : 3*M3 = N)
    (hβpos : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN_big : 8*(d:ℝ)*β ≤ (N:ℝ))
    (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (hs : s₀.val = 0)
    (g : SwCfg d L N hd → Tor d L → ℝ) (back : Bool) :
    ∑ u : Fin M3, γ.remExp β q (γ.secondDir β q P s₀ g back (M3 + u.val)) ≤
      4*(N:ℝ)/β * γ.remExp β q (fun ω => remDirichlet
        (γ.remSeamMat false q * γ.remSegMatSeq β P ω (cycLayer s₀) (2*d*N)) (g ω)) := by
  let K0 := fun ω => γ.remSegMatSeq β P ω (cycLayer s₀) (2*d*N)
  let U := fun ω => γ.remSeamMat false q * K0 ω
  let g_fwd := fun ω => (γ.remSeamMat false q)ᵀ *ᵥ g ω
  have hU_eq (ω) : U ω = γ.remSeamMat false q * K0 ω := rfl
  rw [← γ.remExp_sum_fin, ← γ.remExp_const_mul]
  apply γ.remExp_mono hβpos hq0 hq1
  intro ω hω
  have hint := γ.rem_sum_dirAll_interval_le hβpos hN_big P hω s₀ (R := N)
    (by rw [hs, Nat.zero_add])
  unfold secondDir cutObstacles
  cases back
  · simp only [Bool.false_eq_true, ite_false]
    have hbwd := (hint (g_fwd ω)).2
    have hnorm_drop : normSqT (g_fwd ω) - normSqT ((K0 ω)ᵀ *ᵥ g_fwd ω) ≤ 2 * remDirichlet (U ω) (g ω) := by
      have h1 : normSqT (g_fwd ω) ≤ normSqT (g ω) := (γ.remSeamMat_normSq_le false hq0 hq1 (g ω)).2
      have h2 : (K0 ω)ᵀ *ᵥ g_fwd ω = (U ω)ᵀ *ᵥ g ω := by
        rw [hU_eq ω, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      rw [h2]; linarith only [h1,(normSq_sub_U_le_two_remDirichlet (U ω) (g ω)).2]
    let emb : Fin M3 → Fin N := fun u => ⟨N - (M3 + u.val), by have := u.isLt; omega⟩
    have hinj : Function.Injective emb := by
      intro a b h
      have := congrArg Fin.val h
      dsimp [emb] at this
      exact Fin.ext (by omega)
    refine selected_dir_sum hβpos hN emb hinj hbwd hnorm_drop ?_ ?_
    · intro i
      split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl]
    · intro u
      dsimp only [emb]
      rw [show N - (N - (M3 + u.val)) = M3 + u.val by omega]
  · simp only [ite_true]
    have hfwd := (hint (g ω)).1
    have hnorm_drop : normSqT (g ω) - normSqT (K0 ω *ᵥ g ω) ≤ 2 * remDirichlet (U ω) (g ω) := by
      have h1 : normSqT (U ω *ᵥ g ω) ≤ normSqT (K0 ω *ᵥ g ω) := by
        rw [hU_eq ω, ← Matrix.mulVec_mulVec]; exact (γ.remSeamMat_normSq_le false hq0 hq1 _).1
      linarith only [h1,(normSq_sub_U_le_two_remDirichlet (U ω) (g ω)).1]
    let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by have := u.isLt; omega⟩
    have hinj : Function.Injective emb := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    refine selected_dir_sum hβpos hN emb hinj hfwd hnorm_drop ?_ (fun _ => rfl)
    intro i
    split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl]

end
end TothOCW.GoodTraj
