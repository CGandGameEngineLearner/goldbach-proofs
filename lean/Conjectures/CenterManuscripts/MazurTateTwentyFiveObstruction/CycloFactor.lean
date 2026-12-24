import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.IntegerForm
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloBase

namespace M25.Cyclo
noncomputable section

theorem form_split {x y : ℤ} (hx : ¬5 ∣ x) (hy : ¬5 ∣ y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)) :
    ∃ (e : Fin 2) (t : ℤ), form x y = 5^e.val * t^5 ∧ ¬5 ∣ t ∧ (e=1 → 5 ∣ x+y) := by
  have hp : Prime (5:ℤ) := by norm_num
  have hf : 0 < form x y := form_pos (x := x) (by rintro rfl; exact hx (dvd_zero _))
  by_cases hs : 5 ∣ x+y
  · obtain ⟨k,hk⟩ := hs
    let m := y^4 + 5*(25*k^4-25*k^3*y+10*k^2*y^2-2*k*y^3)
    have he : form x y = 5*m := by
      rw [show x = 5*k-y by omega]
      unfold m form
      ring
    have h5 : ¬5 ∣ m := by
      intro hd
      exact hy (hp.dvd_of_dvd_pow (show 5 ∣ y^4 by unfold m at hd; omega))
    obtain ⟨t,ht⟩ := fifth_root (by omega : 0 < m) h5 (val_of_div hf he hv)
    exact ⟨1,t,by simpa only [ht, Fin.val_one, pow_one] using he,
      fun h => h5 (ht ▸ dvd_pow h (by decide : 5 ≠ 0)), fun _ => ⟨k,hk⟩⟩
  have h5 : ¬5 ∣ form x y := by
    intro hd
    apply hs
    apply hp.dvd_of_dvd_pow (n:=4)
    rw [show (x+y)^4 = form x y + 5*(x*y*(x^2+x*y+y^2)) by unfold form;ring]
    exact dvd_add hd (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := fifth_root hf h5 hv
  exact ⟨0,t,by simpa using ht,fun h => h5 (ht ▸ dvd_pow h (by decide : 5 ≠ 0)),
    fun h => absurd h (by decide)⟩

theorem product_form (x y : ℤ) :
    ((x:O) + ξ*y) * (x+ξ^2*y) * (x+ξ^3*y) * (x+ξ^4*y) = (form x y:ℤ) := by
  unfold form
  push_cast
  linear_combination (ξ^6*y^4+ξ^5*((x:O)*y^3-y^4)+ξ^3*x^2*y^2+
    ξ*(x^2*y^2-x*y^3+y^4)+x^3*y-x^2*y^2+x*y^3-y^4)*geom

theorem product_5 : (1-ξ)*(1-ξ^2)*(1-ξ^3)*(1-ξ^4) = 5 := by
  linear_combination (ξ^6-2*ξ^5+ξ^3+3*ξ-4)*geom

theorem div_five2 : ξ-ξ^2 ∣ 5 :=
  ⟨-4*ξ^3-3*ξ^2-2*ξ-1,by linear_combination (5-4*ξ)*geom⟩
theorem div_five3 : ξ-ξ^3 ∣ 5 :=
  ⟨-2*ξ^3-4*ξ^2-ξ-3,by linear_combination (-2*ξ^2-2*ξ+5)*geom⟩
theorem div_five4 : ξ-ξ^4 ∣ 5 :=
  ⟨-3*ξ^3-ξ^2-4*ξ-2,by linear_combination (-3*ξ^3+2*ξ^2-3*ξ+5)*geom⟩

theorem normalized_div {x y : ℤ} {e : Fin 2} (he : e=1 → 5 ∣ x+y)
    {w : O} (hw : 1-w ∣ 5) : ∃ a : O, x+w*y = (1-w)^e.val*a := by
  fin_cases e
  · exact ⟨(x:O)+w*y,by simp⟩
  · change (1-w)^1 ∣ (x:O)+w*y
    rw [pow_one]
    have h : (5:O) ∣ (x:O)+y := by
      obtain ⟨k,hk⟩ := he rfl
      exact ⟨k,by exact_mod_cast hk⟩
    rw [show (x:O)+w*y=x+y-(1-w)*y by ring]
    exact dvd_sub (dvd_trans hw h) (dvd_mul_right _ _)

theorem normalized_prod {x y t : ℤ} {e : Fin 2}
    (hf : form x y = 5^e.val*t^5) (he : e=1 → 5 ∣ x+y) :
    ∃ a b c d : O, (x:O)+ξ*y=(1-ξ)^e.val*a ∧
      (x:O)+ξ^2*y=(1-ξ^2)^e.val*b ∧ (x:O)+ξ^3*y=(1-ξ^3)^e.val*c ∧
      (x:O)+ξ^4*y=(1-ξ^4)^e.val*d ∧ a*(b*c*d)=(t:O)^5 := by
  obtain ⟨a,ha⟩ := normalized_div he (show 1-ξ ∣ 5 from
    ⟨(1-ξ^2)*(1-ξ^3)*(1-ξ^4),by rw [← product_5]; ring⟩)
  obtain ⟨b,hb⟩ := normalized_div he (show 1-ξ^2 ∣ 5 from
    ⟨(1-ξ)*(1-ξ^3)*(1-ξ^4),by rw [← product_5]; ring⟩)
  obtain ⟨c,hc⟩ := normalized_div he (show 1-ξ^3 ∣ 5 from
    ⟨(1-ξ)*(1-ξ^2)*(1-ξ^4),by rw [← product_5]; ring⟩)
  obtain ⟨d,hd⟩ := normalized_div he (show 1-ξ^4 ∣ 5 from
    ⟨(1-ξ)*(1-ξ^2)*(1-ξ^3),by rw [← product_5]; ring⟩)
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
  apply mul_left_cancel₀ (show (5:O)^e.val ≠ 0 by norm_num)
  have h := product_form x y
  rw [ha,hb,hc,hd,hf] at h
  push_cast at h
  conv_lhs => rw [← product_5,mul_pow,mul_pow,mul_pow]
  exact Eq.trans (by ring) h

end
end M25.Cyclo
