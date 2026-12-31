import Conjectures.TriangleLogSaving.Eg05.Site
import Conjectures.TriangleLogSaving.Eg05.PrimeProgress
import Conjectures.TriangleLogSaving.Eg05.Tau

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {Y B M W P S C h : ℕ}

lemma level_eventual (B : ℕ) (hb : 100000000 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      ∀ S M P W : ℕ, S = Y^B → M = S^10000 → P = S^100 → W = Y^95 →
      height M ≤ Y → Level M P W := by
  obtain ⟨D,hD,pr⟩ := progress_source
  have hq : 0 < 60000*B := by omega
  filter_upwards [tau_eventual _ hq,eventually_ge_atTop 100,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)] with Y ht hy hd
  intro S M P W hs hm hp hw hh
  have yp : 0 < Y := by omega
  have wp : Y ≤ W := hw.symm ▸ Nat.le_pow (by decide)
  have pp : Y ≤ P := by
    rw [hp,hs,←pow_mul]
    exact Nat.le_pow (by omega)
  have he : M = P^100 := by rw [hp,hm,←pow_mul]
  have hl : Real.log M ≤ Y := (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans hh
  refine ⟨⟨⟨hy.trans wp,?_,hl.trans (Nat.cast_le.mpr wp),?_⟩,?_⟩,he,?_,
    pr _ _ (hy.trans pp) (hd.trans (Nat.cast_le.mpr pp)) he (hl.trans (Nat.cast_le.mpr pp))⟩
  · rw [hw,hm,hs,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right yp (by omega)
  · intro n hn hu
    have hn' : n ≤ Y^(60000*B) := by
      rw [hm,hs,←pow_mul,←pow_mul,show B*(10000*6)=60000*B by ring] at hu
      exact hu
    apply (ht n hn hn').trans
    rw [hw]
    exact Nat.pow_le_pow_right yp (by decide)
  · rw [hw,hm,hs,←pow_mul,←pow_mul]
    exact pow_dvd_pow _ (by omega)
  · rw [hw,hp,hs,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right yp (by omega)

lemma height_binary (hb : 10000*B ≤ h) (hu : (h+1)^2 ≤ 2^h) (hy : Y = 2^h)
    (hs : S = Y^B) (hm : M = S^10000) :
    height M ≤ Y := by
  have h₁ : (10000:ℝ)*B ≤ h := by exact_mod_cast hb
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ : ((h:ℝ)+1)^2 ≤ Y := by exact_mod_cast hu.trans_eq hy.symm
  rw [height,hm,hs,hy,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,
    Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  rw [hy,Nat.cast_pow,Nat.cast_ofNat] at h₃
  have hu₁ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) h)
  have hu₂ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (10000:ℝ)*B*h)
  linarith only [hu₁,hu₂,h₃,Nat.cast_nonneg (α:=ℝ) h]

lemma site_T (Y B : ℕ) (hb : 1 ≤ B) : (Y^B)^2500/Y^6*Y^6 = (Y^B)^2500 := by
  apply Nat.div_mul_cancel
  rw [←pow_mul]
  exact pow_dvd_pow Y (by omega)

theorem site_exists (hc : 1 ≤ C) (hb : 100000000+1000*(C+1)^2 ≤ B) (N : ℕ) :
    ∃ s : Site C B, N ≤ s.Y := by
  have ev := (level_eventual B (by omega)).and (supply_eventually.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (firstConstant⁻¹))))
  obtain ⟨L,hL⟩ := ev.exists_forall_of_atTop
  obtain ⟨Q,hQ⟩ := (eventually_poly_le 2).exists_forall_of_atTop
  let h := N + C + 10000*B + L + Q + 100
  let Y := 2^(10*h)
  let S := Y^B
  let M := S^10000
  let P := S^100
  let W := Y^95
  let T := S^2500/Y^6
  have he : h ≤ Y := le_trans (by omega : h ≤ 10*h)
    (Nat.lt_two_pow_self (n:=10*h)).le
  have hw : Y ≤ W := Nat.le_pow (by decide)
  have et : T*Y^6 = S^2500 := site_T Y B (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := hL Y ((by unfold h; omega : L ≤ h).trans he)
  have hh : height M ≤ Y :=
    height_binary (by unfold h; omega : 10000*B ≤ 10*h) (hQ _ (by unfold h; omega)) rfl rfl rfl
  have hd : 1 ≤ (W:ℝ)*firstConstant :=
    (inv_le_iff_one_le_mul₀ firstConstant_pos).mp (h₃.trans (Nat.cast_le.mpr hw))
  refine ⟨⟨h,Y,S,Y^(100*(C+1)),T,M,W,P,Y^94,?_,?_,hc,hb,rfl,rfl,rfl,rfl,rfl,rfl,rfl,et,
    h₁ _ _ _ _ rfl rfl rfl rfl hh,h₂,hh,?_,hd⟩,?_⟩
  · unfold h; omega
  · exact (by unfold h; omega : 100 ≤ h).trans he
  · exact (by unfold h; omega : C ≤ h).trans he
  · exact (by unfold h; omega : N ≤ h).trans he

end EG05
end
