import Conjectures.TriangleLogSaving.Eg05.Stretch

open Finset Conjectures.Goldbach.Ogp07.Peluse
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def cost (e a : ℕ) := (e+1)*(a+4)

lemma cost_pos (e a : ℕ) : 1 ≤ cost e a := by unfold cost; exact Nat.mul_pos (by omega) (by omega)

lemma damp {D e a : ℕ} {x y : ℝ} (hd : 2 ≤ D) (he : 1 ≤ e)
    (h : x^e ≤ ((↑(D^(e+1)):ℝ)^a)*y + ((↑(D^(e+1)):ℝ))⁻¹)
    (hy : y ≤ ((D:ℝ)^cost e a)⁻¹) : x ≤ (D:ℝ)⁻¹ := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : 0 < (D:ℝ) := by linarith
  apply le_of_pow_le_pow_left₀ (by omega : e ≠ 0) (by positivity)
  push_cast at h
  rw [cost,pow_mul] at hy
  have hp : 1 ≤ ((D:ℝ)^(e+1)) := one_le_pow₀ (by linarith)
  have hy' := hy.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hp (by omega : a+1 ≤ a+4)))
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hy' (by positivity)) _).trans ?_)
  rw [pow_succ _ a,mul_inv,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
    ←two_mul,pow_succ,inv_pow,← div_eq_mul_inv]
  field_simp
  linarith

lemma test_span {D e a H : ℕ} (hD : 2 ≤ D) (hH : D^cost e a ≤ H) :
    (D^(e+1))^4 ≤ H := by
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < D)
    (Nat.mul_le_mul_left (e+1) (show 4 ≤ a+4 by omega))).trans hH

def Plane (s d E T : ℕ) :=
  ∀ {N H L D : ℕ}, 1 ≤ N → T ≤ D → D^E ≤ H → 2*H ≤ L →
  ∀ (u v w : Fin s → ℤ) {f : ℤ → ℂ}, SuppTriple N 4 f →
    normBox N (6*H*(6*H*L)) (fun _ : Fin d => 1) f ≤ ((D:ℝ)^E)⁻¹ →
    (𝔼 y ∈ sym H, 𝔼 x ∈ sym H,
      normBox N L (fun j => x*y+u j*x+v j*y+w j) f) ≤ (D:ℝ)⁻¹

theorem plane (s : ℕ) (hs : 2 ≤ s) :
    ∃ d E T : ℕ, s ≤ d ∧ 1 ≤ E ∧ 80 ≤ T ∧ Plane s d E T := by
  obtain ⟨d,e,a,t,j,hd,he,ht,h⟩ := stretch s hs
  obtain ⟨d',e',a',t',j',hd',he',ht',h'⟩ := stretch d (hs.trans hd)
  refine ⟨d',cost e a * cost e' a',t+t',hd.trans hd',
    Nat.mul_pos (cost_pos _ _) (cost_pos _ _),by omega,?_⟩
  intro N H L D hn htD hD hl u v w f hf hb
  let Y : ℤ → ℝ := fun y => normBox N (6*H*L) ((fun i => y+u i) ∘ j) f
  let X : ℤ → ℝ := fun y => 𝔼 x ∈ sym H,
    normBox N L (fun i => x*y+u i*x+v i*y+w i) f
  have hdp : 2 ≤ D := by omega
  have hD' : D^cost e a ≤ H := by
    rw [pow_mul] at hD
    exact (Nat.le_self_pow (Nat.ne_of_gt (cost_pos e' a')) _).trans hD
  have hm : D ≤ D^cost e a := Nat.le_self_pow (Nat.ne_of_gt (cost_pos e a)) _
  have hp : 1 ≤ H := by omega
  have hy : (𝔼 y ∈ sym H, Y y) ≤ ((D:ℝ)^cost e a)⁻¹ := by
    rw [←Nat.cast_pow]
    apply damp (by omega) he' (a:=a')
    · have hL : 2*H ≤ 6*H*L := (show 2*H ≤ 6*H by omega).trans
        (Nat.le_mul_of_pos_right _ (by omega))
      have hh := h' hn ((show t' ≤ D^cost e a by omega).trans
        (Nat.le_self_pow (show e'+1 ≠ 0 by omega) _))
        (test_span (by omega) (by rw [←pow_mul]; exact hD)) hL
        (fun _ => 1) (u ∘ j) hf
      simpa only [Y,Function.comp_def,one_mul] using hh
    · rw [Nat.cast_pow,←pow_mul]
      exact hb
  have hx (y : ℤ) : 0 ≤ X y :=
    expect_nonneg fun _ _ => normBox_nonneg (by omega : 1 ≤ s) _ (plain hf)
  apply damp hdp he (a:=a) (y:=𝔼 y ∈ sym H, Y y)
  · have hw (y : ℤ) : X y ^ e ≤ ((↑(D^(e+1)):ℝ)^a)*Y y + (↑(D^(e+1)):ℝ)⁻¹ := by
      have ih := h hn ((show t ≤ D by omega).trans
        (Nat.le_self_pow (show e+1 ≠ 0 by omega) _)) (test_span hdp hD') hl
        (fun i => y+u i) (fun i => v i*y+w i) hf
      unfold X Y
      simp only [show ∀ i (x : ℤ), x*y+u i*x+v i*y+w i = (y+u i)*x+(v i*y+w i)
        from fun _ _ => by ring]
      exact ih
    have hX := (mean_pow (sym_ne (H:=H)) (fun y _ => hx y) e).trans
      (expect_le_expect (fun y _ => hw y))
    rw [expect_add_distrib,←mul_expect,expect_const sym_ne] at hX
    exact hX
  · exact hy

end EG05.Uniform
end
