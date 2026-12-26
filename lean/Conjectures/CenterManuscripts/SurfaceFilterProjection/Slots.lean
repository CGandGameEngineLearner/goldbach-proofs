import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Complete
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Sound
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Reflect

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg

def Regular (τ : Test) : Prop := ¬ IsSquare τ.r ∧ τ.b ≠ 0 ∧
    (τ.β ≠ 0 ∨ (τ.sq = false ∧ τ.α ≠ 0))
def adj (r : ℤ) (τ : Test) : Test := {τ with β := τ.β / r}
variable (C : LCfg)

lemma regularGate (w j : ℕ) (hw : w ∈ C.R) (hj : j ∈ C.J) (f : Quad)
    (a b : Fin C.n) (hab : a ≠ b) :
    Regular (mkT (mh w + mh j) (bb w j) f (C.Kp w j) (mh a.val - mh b.val) (den C 1 w j)) := by
  have hwJ : w ∉ C.J := by rw [C.mem_R] at hw; rw [C.mem_J];omega
  have hjR : j ∉ C.R := by rw [C.mem_J] at hj;rw [C.mem_R];omega
  have hgap := gap_ne (i:=w) (j:=j) (fun e => hwJ (e.symm ▸ hj))
  have hk := C.Kp_ne w j hjR
  have hd : den C 1 w j ≠ 0 := by
    have := C.Bs_ne; have := C.ps_ne j; have := C.ps'_ne w j hwJ
    have := mh_pos j
    unfold den; positivity
  have hl : (mh a.val : ℚ) - mh b.val ≠ 0 := by exact_mod_cast C.mh_sub_ne hab
  have hb : bb w j ≠ 0 := by unfold bb; positivity
  unfold mkT
  split_ifs with ha <;> refine ⟨not_square_mod3 _ (ipt_r_mod3 _ _),hb,Or.inl ?_⟩ <;> simp only
  · exact div_ne_zero (neg_ne_zero.mpr hl) hd
  · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl) (pow_ne_zero _ hk)) (mul_ne_zero (by exact_mod_cast ha) hd)

lemma regular : ∀ τ ∈ trials C 1, Regular τ := by
  intro τ hτ
  simp only [trials,List.mem_append,List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · obtain ⟨⟨i,j⟩,-,rfl⟩ := List.mem_map.mp h
    exact ⟨not_square_mod3 _ (ipt_r_mod3 i j),by simp [bb],by simp⟩
  · obtain ⟨j,-,hj⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    have := mh_pos j
    rcases hj with rfl | rfl
    · exact ⟨not_square_mod3 _ (by change (2 * mh j) % 3 = 2; rw [Int.mul_emod,mh_mod3]; norm_num),
        this.ne',by simp⟩
    · exact ⟨not_square_mod3 _ (by change (26 * mh j) % 3 = 2; rw [Int.mul_emod,mh_mod3];norm_num),
        show 5 * mh j ≠ 0 by positivity,by simp⟩
  · obtain ⟨⟨i,j⟩,-,rfl⟩ := List.mem_map.mp h
    exact ⟨not_square_mod3 _ (ipt_r_mod3 i j),by simp [bb],by simp⟩
  · obtain ⟨u,-,hu⟩ := List.mem_flatMap.mp h
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hu
    obtain ⟨h12,h13,h23⟩ := C.hdist _ (List.get_mem C.gs u)
    rcases hu with rfl | rfl | rfl
    · exact regularGate C _ _ (C.wire_mem _) (C.opl_mem u) _ _ _ h23
    · exact regularGate C _ _ (C.wire_mem _) (C.opl_mem u) _ _ _ (Ne.symm h13)
    · exact regularGate C _ _ (C.wire_mem _) (C.opl_mem u) _ _ _ h12
  · exact ⟨not_square_mod3 _ (ipt_r_mod3 _ _),by simp [tPin,bb],
      Or.inr ⟨rfl,one_div_ne_zero (C.Kp_ne _ _ C.aux_notR)⟩⟩

lemma adj_gate (r : ℤ) (w j : ℕ) (f : Quad) (a l : ℚ) :
    adj r (mkT (mh w+mh j) (bb w j) f a l (den C 1 w j)) = mkT (mh w+mh j) (bb w j) f a l (den C r w j) := by
  have hd : den C r w j = den C 1 w j * r := by unfold den; push_cast; ring
  unfold mkT; split_ifs <;> simp [adj,hd,div_eq_mul_inv] <;> ring

lemma adj_trials (r : ℤ) (hr : r ≠ 0) (p q : P3) (e : ℕ) :
    (∀ τ ∈ trials C r, τ.val p q e = 0) ↔ (∀ τ ∈ trials C 1, (adj r τ).val p q e = 0) := by
  have az (τ : Test) (h : τ.sq = false) (ha : τ.α = 0) (hc : τ.c0 = 0) (hd : τ.c1 = 0) :
      (adj r τ).val p q e = 0 ↔ τ.val p q e = 0 := by
    simp [adj,Test.val,Test.pt,h,ha,hc,hd,hr]
  simp only [trials,List.forall_mem_append]
  have hp : ∀ τ ∈ C.tP, adj r τ = τ := by
    intro τ ht; obtain ⟨a,-,rfl⟩ := List.mem_map.mp ht; simp [adj]
  have h2 : ∀ τ ∈ two C, (adj r τ).val p q e = 0 ↔ τ.val p q e = 0 := by
    intro τ ht; obtain ⟨j,-,hj⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> exact az _ rfl rfl rfl rfl
  have hq : ∀ τ ∈ C.tQ, (adj r τ).val p q e = 0 ↔ τ.val p q e = 0 := by
    intro τ ht; obtain ⟨a,-,rfl⟩ := List.mem_map.mp ht; exact az _ rfl rfl rfl rfl
  have ht : adj r C.tPin = C.tPin := by simp [adj,tPin]
  simp +contextual only [hp,h2,hq,List.forall_mem_flatMap,gates,List.forall_mem_cons,
    adj_gate,List.forall_mem_nil,and_true,ht]

end
end SFP
