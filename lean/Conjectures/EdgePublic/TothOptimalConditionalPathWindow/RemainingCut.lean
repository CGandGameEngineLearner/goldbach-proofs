import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingDissipation
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusSlicePairing

namespace TothOCW.GoodTraj

noncomputable section
open Finset Matrix
open scoped Classical Matrix

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q : ℝ}
  (γ : GoodTraj d L N j hL hd hN x y M K)

def cutFactor (q : ℝ) (s : Fin (numLayers d N)) (v : Tor d L) : ℝ :=
  if s.val + 1 < numLayers d N then 1
  else if v ∈ γ.vRem ∧ v ≠ y then 1-q else 0

def cutProd (q : ℝ) (A : Fin (numLayers d N) → Matrix (Tor d L) (Tor d L) ℝ)
    (s : Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k+1 => (Matrix.diagonal (γ.cutFactor q (cycLayer s k)) * A (cycLayer s k)) * cutProd q A s k

lemma cutProd_add (q : ℝ) (A : Fin (numLayers d N) → Matrix (Tor d L) (Tor d L) ℝ)
    (s : Fin (numLayers d N)) (a b : ℕ) :
    γ.cutProd q A s (a+b) = γ.cutProd q A (cycLayer s a) b * γ.cutProd q A s a := by
  induction b with
  | zero => simp [cutProd]
  | succ b ih =>
    rw [← Nat.add_assoc,cutProd,ih,cutProd,cycLayer_add_val]
    simp only [Matrix.mul_assoc]

def cutMat (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) :=
  γ.cutProd q (γ.remLayerMat β P ω)

def cutBox (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ) :=
  γ.cutProd q (γ.remLayerBox β P ω x₀ A)

lemma cutMat_inner (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    {s : Fin (numLayers d N)} {k : ℕ} (hk : s.val + k < numLayers d N) :
    γ.cutMat β q P ω s k = γ.remSegMatSeq β P ω (cycLayer s) k := by
  unfold cutMat
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (cycLayer s k).val + 1 < numLayers d N := by
      simp only [cycLayer, Nat.mod_eq_of_lt (show s.val+k < numLayers d N by omega)]
      omega
    have hd : Matrix.diagonal (γ.cutFactor q (cycLayer s k)) = 1 := by
      ext v w
      simp [Matrix.diagonal_apply,Matrix.one_apply,cutFactor,h]
    rw [cutProd,ih (by omega),hd,one_mul,remSegMatSeq]

lemma cutBox_inner (β q : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) {s : Fin (numLayers d N)} {k : ℕ}
    (hk : s.val + k < numLayers d N) :
    γ.cutBox β q P ω x₀ A s k = γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k := by
  unfold cutBox
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (cycLayer s k).val + 1 < numLayers d N := by
      simp only [cycLayer, Nat.mod_eq_of_lt (show s.val+k < numLayers d N by omega)]
      omega
    have hd : Matrix.diagonal (γ.cutFactor q (cycLayer s k)) = 1 := by
      ext v w
      simp [Matrix.diagonal_apply,Matrix.one_apply,cutFactor,h]
    rw [cutProd,ih (by omega),hd,one_mul,remSegBoxSeq]

lemma cutMat_full (β q : ℝ) (s : Fin (numLayers d N)) (T : Finset (Tor d L))
    (ω : SwCfg d L N hd) :
    γ.cutMat β q (γ.remPinP true s T) ω s (numLayers d N) = γ.remU true β q s T ω := by
  let P := γ.remPinP true s T
  let e : Fin (numLayers d N) := ⟨0,numLayers_pos hd hN⟩
  let k := numLayers d N - s.val
  have hk : s.val + k = numLayers d N := Nat.add_sub_of_le s.isLt.le
  have hfirst : cycLayer s k = e := by
    apply Fin.ext
    simp [cycLayer,hk,e]
  have hlast : γ.cutMat β q P ω s k =
      γ.remSeamMat true q * γ.remSegMatSeq β P ω (cycLayer s) k := by
    have hkp : 0 < k := Nat.sub_pos_of_lt s.isLt
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
    have hl' : s.val + l < numLayers d N := by omega
    have hnot : ¬ (cycLayer s l).val + 1 < numLayers d N := by
      simp only [cycLayer,Nat.mod_eq_of_lt hl']
      omega
    have hdiag : Matrix.diagonal (γ.cutFactor q (cycLayer s l)) = γ.remSeamMat true q := by
      ext v u
      rw [Matrix.diagonal_apply,γ.remSeamMat_true_apply]
      by_cases hvu : v = u <;> simp [cutFactor,hnot,hvu]
    have hinner := γ.cutMat_inner β q P ω hl'
    unfold cutMat at hinner ⊢
    rw [hl, cutProd,hdiag,hinner,remSegMatSeq,Matrix.mul_assoc]
  have htail : γ.cutMat β q P ω e s.val =
      γ.remSegMatSeq β P ω (cycLayer e) s.val := γ.cutMat_inner β q P ω (by simpa [e] using s.isLt)
  unfold cutMat at hlast htail
  have he : k+s.val = numLayers d N := by omega
  have hsplit := γ.cutProd_add q (γ.remLayerMat β P ω) s k s.val
  rw [he, hfirst, hlast, htail, ← Matrix.mul_assoc] at hsplit
  exact hsplit

lemma cut_estimates {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) (k : ℕ) (v u : Tor d L) :
    let B := γ.cutBox β q P ω x₀ A s k v u
    let C := γ.cutMat β q P ω s k v u
    let X := γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k v u
    let Y := γ.remSegMatSeq β P ω (cycLayer s) k v u
    0 ≤ B ∧ B ≤ C ∧ B ≤ X ∧ C ≤ Y ∧ C-B ≤ Y-X := by
  dsimp only [cutBox,cutMat]
  induction k generalizing v with
  | zero => simp [cutProd,remSegMatSeq,remSegBoxSeq,Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    let t := cycLayer s k
    let f := γ.cutFactor q t v
    have hf : 0 ≤ f ∧ f ≤ 1 := by unfold f cutFactor; split_ifs <;> constructor <;> linarith
    rw [cutProd,cutProd,remSegBoxSeq,remSegMatSeq]
    simp only [Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,← Finset.sum_sub_distrib]
    have aux (w : Tor d L) :
        let b := γ.remLayerBox β P ω x₀ A t v w
        let a := γ.remLayerMat β P ω t v w
        let B := γ.cutProd q (γ.remLayerBox β P ω x₀ A) s k w u
        let C := γ.cutProd q (γ.remLayerMat β P ω) s k w u
        let X := γ.remSegBoxSeq β P ω x₀ A (cycLayer s) k w u
        let Y := γ.remSegMatSeq β P ω (cycLayer s) k w u
        0 ≤ f*b*B ∧ f*b*B ≤ f*a*C ∧ f*b*B ≤ b*X ∧ f*a*C ≤ a*Y ∧
          f*a*C - f*b*B ≤ a*Y - b*X := by
      intro b a B C X Y
      obtain ⟨hB,hBC,hBX,hCY,hsub⟩ := ih w
      have hb : 0 ≤ b := γ.remLayerBox_nonneg hβ P ω x₀ A t v w
      have hba : b ≤ a := γ.remLayerBox_le_remLayerMat hβ P ω x₀ A t v w
      have ha := hb.trans hba
      have hc := hB.trans hBC
      have hfb := mul_nonneg hf.1 hb
      have hfa := mul_nonneg hf.1 ha
      have hle := mul_le_mul (mul_le_mul_of_nonneg_left hba hf.1) hBC hB hfa
      refine ⟨mul_nonneg hfb hB, hle,
        mul_le_mul (mul_le_of_le_one_left hb hf.2) hBX hB hb,
        mul_le_mul (mul_le_of_le_one_left ha hf.2) hCY hc ha, ?_⟩
      have hdiff : 0 ≤ a*C - b*B := sub_nonneg.mpr (mul_le_mul hba hBC hB ha)
      have hbase := mul_le_of_le_one_left hdiff hf.2
      have hsub' : C-B ≤ Y-X := hsub
      have hbound : C ≤ Y := hCY
      linarith only [hbase, mul_le_mul_of_nonneg_left hsub' hb,
        mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hba)]
    exact ⟨Finset.sum_nonneg (fun w _ => (aux w).1),
      Finset.sum_le_sum (fun w _ => (aux w).2.1),
      Finset.sum_le_sum (fun w _ => (aux w).2.2.1),
      Finset.sum_le_sum (fun w _ => (aux w).2.2.2.1),
      Finset.sum_le_sum (fun w _ => (aux w).2.2.2.2)⟩


def cutObstacles (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :=
  γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω

private lemma seam_obstacles {P : Finset (VNet d L N)} (hP : softPins d L N ⊆ P)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) {s : Fin (numLayers d N)}
    (hs : ¬ s.val + 1 < numLayers d N) {v u : Tor d L} (hv : v ∈ γ.vRem) (hne : v ≠ y)
    (he : layerPerm hL hd ω s u = v) :
    v ∈ γ.cutObstacles P ω (nextLayer s) ↔ u ∈ γ.cutObstacles P ω s := by
  let e : Fin (numLayers d N) := ⟨0,numLayers_pos hd hN⟩
  let σ := Equiv.swap x y
  let f := remNetPerm hL hd hN σ ω
  let Q := remBlockedSet hL hd hN σ P ω
  have hna : v ∉ γ.occAfter := (Finset.mem_sdiff.mp hv).2
  have hnx : v ≠ x := fun h => hna (h.symm ▸ γ.x_mem_occAfter)
  have hswap : σ v = v := Equiv.swap_apply_of_ne_of_ne hnx hne
  have hnext : nextLayer s = e := by simp [nextLayer,hs,e]
  have hum : u ∉ γ.occAt s := by
    intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    have hvb : v ∈ γ.occBefore := by
      apply Finset.mem_image.mpr
      refine ⟨a,Finset.mem_univ _,?_⟩
      have heq : s.succ = ⟨numLayers d N,by omega⟩ := Fin.ext (by simp; omega)
      rw [← heq, ← γ.realizes_layerPerm hω.1,ha,he]
    apply hna
    rw [← γ.occBefore_eq_swap_occAfter]
    exact Finset.mem_image.mpr ⟨v,hvb,hswap⟩
  have hvn : v ∉ γ.occAt e := hna
  have hstep : f (Sum.inl (s,u)) = Sum.inr (v,false) := by
    change remBasePerm hd hN σ (Sum.inl (s,layerPerm hL hd ω s u)) = _
    simp [he,remBasePerm,hs,hswap]
  have hi (z) : f z ∈ Q ↔ z ∈ Q := remBlockedSet_inv hL hd hN σ P ω z
  have hq : Sum.inr (v,true) ∉ Q := by
    intro h
    exact (Finset.mem_filter.mp h).2 0 (hP (mem_image.mpr ⟨v,mem_univ _,rfl⟩))
  rw [hnext]
  simp only [cutObstacles,mem_union,hvn,hum,false_or,remBlockedAtLayer,
    mem_filter,mem_univ,true_and]
  change Sum.inl (e,v) ∈ Q ↔ Sum.inl (s,u) ∈ Q
  rw [← hi (Sum.inl (s,u)),hstep]
  cases hw : ω (Sum.inr v) with
  | false =>
    have h : f (Sum.inr (v,false)) = Sum.inl (e,v) := by
      simp [f,remNetPerm_from_seam_false,hw,e]
    rw [← h,hi]
  | true =>
    have h : f (Sum.inr (v,true)) = Sum.inl (e,v) := by
      change remBasePerm hd hN σ (swPerm hL hd ω (Sum.inr (v,true))) = _
      simp [swPerm,hw,remBasePerm,e]
    have h' : f (Sum.inr (v,false)) = Sum.inr (v,true) := by
      simp [f,remNetPerm_from_seam_false,hw]
    rw [← h, hi, ← hi (Sum.inr (v,false)), h']

lemma cutLayer_support {P : Finset (VNet d L N)} (hP : softPins d L N ⊆ P)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) {s : Fin (numLayers d N)} {v u : Tor d L}
    (hf : γ.cutFactor q s v ≠ 0) (ha : γ.remLayerMat β P ω s v u ≠ 0) :
    v ∈ γ.cutObstacles P ω (nextLayer s) ↔ u ∈ γ.cutObstacles P ω s := by
  by_cases hs : s.val+1 < numLayers d N
  · by_contra hdif
    exact ha (γ.remLayerMat_block_diag_inner β P hω hs v u (fun e => hdif (iff_of_eq e)))
  have hv : v ∈ γ.vRem ∧ v ≠ y := by
    by_contra hv
    simp [cutFactor,hs,hv] at hf
  have hpre : v ∈ γ.cutObstacles P ω (nextLayer s) ↔ layerPerm hL hd ω s v ∈ γ.cutObstacles P ω s :=
    γ.seam_obstacles hP hω hs hv.1 hv.2 (layerPerm_involutive hL hd ω s v)
  by_cases hu : u ∈ γ.cutObstacles P ω s ∨ mate (layerM hd s) u ∈ γ.cutObstacles P ω s
  · have he : layerPerm hL hd ω s u = v := by
      by_contra he
      apply ha
      unfold cutObstacles at hu
      simp only [remLayerMat,hu,ite_true,if_neg (Ne.symm he)]
    exact γ.seam_obstacles hP hω hs hv.1 hv.2 he
  have hor : v = u ∨ v = mate (layerM hd s) u := by
    by_contra! h
    apply ha
    unfold cutObstacles at hu
    simp only [remLayerMat,hu,h.1,h.2,ite_false]
  rw [hpre]
  push Not at hu
  constructor
  · intro hp
    rcases layerPerm_eq_self_or_mate hL hd ω s v with h | h <;>
      rw [h] at hp <;> rcases hor with rfl | rfl
    · exact hp
    · exact (hu.2 hp).elim
    · exact (hu.2 hp).elim
    · rwa [mate_invol hL] at hp
  · exact fun h => (hu.1 h).elim

lemma cutBox_support {P : Finset (VNet d L N)} (hP : softPins d L N ⊆ P)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) {s : Fin (numLayers d N)} {v u : Tor d L}
    {x₀ : Fin d → ℤ} {A : ℝ} {k : ℕ} (h : γ.cutBox β q P ω x₀ A s k v u ≠ 0) :
    v ∈ γ.cutObstacles P ω (cycLayer s k) ↔ u ∈ γ.cutObstacles P ω s := by
  unfold cutBox at h
  induction k generalizing v with
  | zero =>
    simp only [cutProd,Matrix.one_apply] at h
    have he : v = u := by by_contra he; simp [he] at h
    rw [he,cycLayer_zero]
  | succ k ih =>
    rw [cutProd,Matrix.mul_apply] at h
    obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.diagonal_mul, remLayerBox] at hw
    split at hw
    · have hp := γ.cutLayer_support hP hω (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
        (right_ne_zero_of_mul (left_ne_zero_of_mul hw))
      rw [cycLayer_succ]
      exact hp.trans (ih (right_ne_zero_of_mul hw))
    · simp at hw

end
end TothOCW.GoodTraj
