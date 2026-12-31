import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCut
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutEstimates
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceSelection

namespace TothOCW.GoodTraj
noncomputable section
open Finset Matrix
open scoped Classical Matrix

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q : ℝ}
  (γ : GoodTraj d L N j hL hd hN x y M K)

private lemma cut_dir_sum {m n r : ℕ} {β D T : ℝ} (hβ : 0 < β) (hn : 0 < n)
    (emb : Fin m → Fin r) (hinj : Function.Injective emb)
    {f : Fin r → ℝ} {g : Fin m → ℝ}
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
  <;> ring

lemma cut_middle {m : ℕ} (hm : 0 < m) (hNm : N = 12*m) (s : Fin (numLayers d N)) :
    ∃ l a t : ℕ, (cycLayer s l).val = 2*d*a ∧
      (cycLayer s l).val + 2*d*(3*m) < numLayers d N ∧
      l + 2*d*(3*m) + t = numLayers d N := by
  have hs := s.isLt
  have hS : numLayers d N = 12 * (2*d*m) := by unfold numLayers; rw [hNm]; ring
  have hp : 0 < 2*d*m := by omega
  have h3 : 2*d*(3*m) = 3*(2*d*m) := by ring
  have h6 : 2*d*(6*m) = 6*(2*d*m) := by ring
  by_cases h : s.val ≤ 2*d*(6*m)
  · let l := 2*d*(6*m) - s.val
    have he : (cycLayer s l).val = 2*d*(6*m) := by
      change (s.val+l) % _ = _
      rw [Nat.add_sub_of_le h,Nat.mod_eq_of_lt (by omega)]
    exact ⟨l,6*m,numLayers d N - (l+2*d*(3*m)),he,by omega,by unfold l; omega⟩
  · let l := numLayers d N - s.val
    have he : (cycLayer s l).val = 2*d*0 := by
      change (s.val+l) % _ = _
      rw [Nat.add_sub_of_le hs.le,Nat.mod_self,mul_zero]
    exact ⟨l,0,numLayers d N - (l+2*d*(3*m)),he,by omega,by unfold l; omega⟩

lemma cut_round_val (e : Fin (numLayers d N)) {R r : ℕ}
    (hs : e.val + 2*d*R < numLayers d N) (hr : r ≤ R) :
    (cycLayer e (2*d*r)).val = e.val + 2*d*r :=
  Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_left (2*d) hr; omega)

lemma cut_choose (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) {m : ℕ} (hm : 0 < m) (hNm : N = 12*m)
    (hK : 2*K ≤ m)
    (e : Fin (numLayers d N)) {a : ℕ} (ha : e.val = 2*d*a)
    (hs : e.val + 2*d*(3*m) < numLayers d N)
    (r : Fin m → ℕ) (hr : ∀ i, r i < 3*m) (hi : Function.Injective r)
    (E : Fin m → ℝ) (hE : ∀ i, 0 ≤ E i) {D : ℝ} (hD : 0 ≤ D)
    (he : ∑ i, E i ≤ 4 * (N : ℝ) / β * D) :
    ∃ i, E i ≤ 96 * D / β ∧
      γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω (cycLayer e (2*d*r i))) ≤
        (d : ℝ) * (L : ℝ)^d * β / (N : ℝ) := by
  let J := univ.filter γ.isJumpLayer
  let bad := univ.filter (fun i => ∃ j ∈ J, 2*d*(a+r i) ≤ j.val ∧ j.val < 2*d*(a+r i+1))
  have hb : bad.card ≤ K := (rounds_meeting_card_le (2*d) (fun i => a+r i)
    (fun _ _ h => hi (Nat.add_left_cancel h)) J).trans γ.card_isJumpLayer_le
  have hmean : (∑ i, E i) / (m:ℝ) ≤ 48 * D / β := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    refine he.trans_eq ?_
    rw [hNm]
    push_cast
    ring
  obtain ⟨i,hb',hei⟩ := choose_small_energy hm E hE bad (by omega) (by positivity) hmean
  refine ⟨i,hei.trans_eq (by ring),?_⟩
  have hcy := cut_round_val e hs (hr i).le
  have ht : (cycLayer e (2*d*r i)).val + 2*d ≤ numLayers d N := by
    rw [hcy, Nat.add_assoc, ← Nat.mul_succ,Nat.succ_eq_add_one]
    have := Nat.mul_le_mul_left (2*d) (show r i + 1 ≤ 3*m from hr i)
    omega
  apply γ.remProb_not_remJumpFreeRound_le hβ hq0 hq1 P ht
  intro k hk
  apply hb'
  refine mem_filter.mpr ⟨mem_univ _, ⟨⟨_, _⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, ?_, ?_⟩⟩
  · dsimp; rw [hcy,ha,Nat.mul_add]; omega
  · dsimp; rw [hcy,ha,Nat.mul_succ,Nat.mul_add]; omega


lemma cut_drop (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) {l w t : ℕ} (h : l+w+t = numLayers d N)
    (hs : (cycLayer s l).val + w < numLayers d N) (g : Tor d L → ℝ) :
    let F := γ.cutMat β q P ω s l
    let G := γ.remSegMatSeq β P ω (cycLayer (cycLayer s l)) w
    let H := γ.cutMat β q P ω (cycLayer (cycLayer s l) w) t
    let D := remDirichlet (γ.cutMat β q P ω s (numLayers d N)) g
    normSqT (F *ᵥ g) - normSqT (G *ᵥ F *ᵥ g) ≤ 2*D ∧
    normSqT (Hᵀ *ᵥ g) - normSqT (Gᵀ *ᵥ Hᵀ *ᵥ g) ≤ 2*D := by
  intro F G H D
  have he : γ.cutMat β q P ω s (numLayers d N) = H * (G * F) := by
    rw [← h,γ.cutMat_add,γ.cutMat_add _ _ _ _ s l w,γ.cutMat_inner _ _ _ _ hs]
    unfold H
    rw [cycLayer_add_val]
  have ht := normSq_sub_U_le_two_remDirichlet (γ.cutMat β q P ω s (numLayers d N)) g
  change normSqT g - _ ≤ 2*D ∧ normSqT g - _ ≤ 2*D at ht
  rw [he,Matrix.transpose_mul,Matrix.transpose_mul] at ht
  simp only [← Matrix.mulVec_mulVec] at ht
  constructor
  · refine le_trans (sub_le_sub (γ.cut_norm hβ hq0 hq1 P ω s l g).1
      (γ.cut_norm hβ hq0 hq1 P ω (cycLayer (cycLayer s l) w) t _).1) ht.1
  · refine le_trans (sub_le_sub (γ.cut_norm hβ hq0 hq1 P ω (cycLayer (cycLayer s l) w) t g).2
      (γ.cut_norm hβ hq0 hq1 P ω s l _).2) ht.2

def cutEnergy (β q : ℝ) (P : Finset (VNet d L N))
    (s : Fin (numLayers d N)) (l t R i : ℕ) (back : Bool)
    (g : SwCfg d L N hd → Tor d L → ℝ) (ω : SwCfg d L N hd) : ℝ :=
  let e := cycLayer s l
  let mid := cycLayer e (2*d*i)
  let checkAt := if back then mid else cycLayer e (2*d*(i-1))
  let Y := if back then γ.cutMat β q P ω s (l+2*d*i) *ᵥ g ω
    else (γ.cutMat β q P ω mid (2*d*(R-i)+t))ᵀ *ᵥ g ω
  if γ.RemJumpFreeRound P ω checkAt then dirAll (γ.cutObstacles P ω mid) Y else 0

set_option maxHeartbeats 550000 in
lemma cut_energy_sum (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hNbig : 8 * (d:ℝ) * β ≤ (N:ℝ))
    (P : Finset (VNet d L N)) {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω)
    (s : Fin (numLayers d N)) {m l t : ℕ} (hm : 0 < m)
    (h : l+2*d*(3*m)+t = numLayers d N)
    (hs : (cycLayer s l).val + 2*d*(3*m) < numLayers d N)
    (g : SwCfg d L N hd → Tor d L → ℝ) (back : Bool) :
    (∑ i : Fin m, γ.cutEnergy β q P s l t (3*m) (m+i.val) back g ω) ≤
      4 * (N:ℝ) / β * remDirichlet (γ.cutMat β q P ω s (numLayers d N)) (g ω) := by
  let e := cycLayer s l
  let R := 3*m
  have hint := γ.rem_sum_dirAll_interval_le hβ hNbig P hω e (R := R) hs.le
  have hdrop := γ.cut_drop hβ hq0 hq1 P ω s h hs (g ω)
  cases back
  · let emb : Fin m → Fin R := fun i => ⟨R-(m+i.val),by unfold R; omega⟩
    have hi : Function.Injective emb := by
      intro i k hk
      have he := congrArg Fin.val hk
      apply Fin.ext
      dsimp [emb,R] at he
      omega
    refine cut_dir_sum hβ hN emb hi
      (hint ((γ.cutMat β q P ω (cycLayer e (2*d*R)) t)ᵀ *ᵥ g ω)).2 hdrop.2
      (fun i => by split <;> [exact dirAll_nonneg _ _; exact le_rfl]) ?_
    intro i
    have hR : m+i.val < R := by unfold R; omega
    have ht : R - (emb i).val = m+i.val := by dsimp [emb]; omega
    have hj : R - 1 - (emb i).val = m+i.val-1 := by dsimp [emb]; omega
    have hsum : 2*d*(m+i.val) + 2*d*(R-(m+i.val)) = 2*d*R := by
      rw [← Nat.mul_add,Nat.add_sub_of_le hR.le]
    have hmid := cut_round_val e hs hR.le
    have hmi : (cycLayer e (2*d*(m+i.val))).val + 2*d*(R-(m+i.val)) < numLayers d N := by
      rw [hmid, Nat.add_assoc,hsum]
      exact hs
    have hbefore : (cycLayer e (2*d*(m+i.val-1))).val + 2*d < numLayers d N := by
      rw [cut_round_val e hs (show m+i.val-1 ≤ R by omega),Nat.add_assoc, ← Nat.mul_succ,
        show (m+i.val-1).succ = m+i.val by omega, ← hmid]
      exact (cycLayer e (2*d*(m+i.val))).isLt
    have hcyc : cycLayer e (2*d*(m+i.val)) =
        ⟨(cycLayer e (2*d*(m+i.val-1))).val + 2*d,hbefore⟩ := by
      apply Fin.ext
      rw [hmid]
      dsimp only
      rw [cut_round_val e hs (show m+i.val-1 ≤ R by omega),Nat.add_assoc,← Nat.mul_succ,
        show (m+i.val-1).succ = m+i.val by omega]
    simp only [cutEnergy,Bool.false_eq_true,ite_false]
    rw [ht,hj]
    split
    next hjf =>
      have hb : γ.cutObstacles P ω (cycLayer e (2*d*(m+i.val))) =
          γ.cutObstacles P ω (cycLayer e (2*d*(m+i.val-1))) := by
        rw [hcyc]
        exact γ.remBlocked_union_const_through_round P hω hjf (2*d) le_rfl hbefore
      change dirAll (γ.cutObstacles P ω (cycLayer e (2*d*(m+i.val))))
        ((γ.cutMat β q P ω (cycLayer e (2*d*(m+i.val))) (2*d*(R-(m+i.val))+t))ᵀ *ᵥ g ω) = _
      rw [hb,γ.cutMat_add,cycLayer_add_val e (2*d*(m+i.val)) (2*d*(R-(m+i.val))),hsum,γ.cutMat_inner _ _ _ _ hmi,
        Matrix.transpose_mul,← Matrix.mulVec_mulVec] <;> rfl
    · rfl
  · let emb : Fin m → Fin R := fun i => ⟨m+i.val,by unfold R; omega⟩
    have hi : Function.Injective emb := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    refine cut_dir_sum hβ hN emb hi (hint (γ.cutMat β q P ω s l *ᵥ g ω)).1 hdrop.1
      (fun i => by split <;> [exact dirAll_nonneg _ _; exact le_rfl]) ?_
    intro i
    have hmi : e.val + 2*d*(m+i.val) < numLayers d N := by
      have := Nat.mul_le_mul_left (2*d) (show m+i.val ≤ 3*m by omega)
      unfold e
      omega
    simp only [cutEnergy,ite_true,emb]
    rw [γ.cutMat_add β q P ω s l,γ.cutMat_inner β q P ω hmi,← Matrix.mulVec_mulVec]
    simp only [e,cutObstacles]
end
end TothOCW.GoodTraj
