import Mathlib

namespace RoughH

private theorem costErr {C t d j B : ℝ} {x z : ℕ} (hC : 1 ≤ C)
    (ht : 100000000*C ≤ t) (hB : 0 ≤ B)
    (hj : j ≤ 1024*t^z) (h : d*t^(x+(z+7)) ≤ j*B) :
    4*C*t^x*d ≤ B := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have h1 : 4*C*j ≤ t^(z+7) := by
    calc
      _ ≤ 4*C*(1024*t^z) := by gcongr
      _ = t^z*(4096*C) := by ring
      _ ≤ t^z*t^7 := by
        gcongr
        exact (show 4096*C ≤ t by linarith).trans (le_self_pow₀ ht1 (by decide))
      _ = _ := (pow_add _ _ _).symm
  apply le_of_mul_le_mul_right _ (show 0 < t^(z+7) by positivity)
  calc
    _ = 4*C*(d*t^(x+(z+7))) := by rw [pow_add t x]; ring
    _ ≤ 4*C*(j*B) := by gcongr
    _ = 4*C*j*B := by ring
    _ ≤ t^(z+7)*B := by gcongr
    _ = _ := mul_comm _ _

theorem nums (n h j a u v da db du dv : ℕ) (C t : ℝ) (hC : 1 ≤ C) (ht : 100000000*C ≤ t) (hn : 2*t^24 ≤ n)
    (hh : t^12 ≤ 64*(h:ℝ)) (hh' : (h:ℝ) ≤ 32*t^12) (hj : (j:ℝ) ≤ 32*t^12)
    (hu : (n:ℝ) ≤ C*t^20*((u:ℝ)+du)) (hv : (n:ℝ) ≤ C*t^20*((v:ℝ)+dv))
    (ha : (h:ℝ)*n ≤ C*t^60*((a:ℝ)+da+db))
    (hdu : (du:ℝ)*t^39 ≤ j*(n:ℝ)) (hdv : (dv:ℝ)*t^39 ≤ j*(n:ℝ))
    (hda : (da:ℝ)*t^79 ≤ (h:ℝ)*h*n) (hdb : (db:ℝ)*t^99 ≤ (h:ℝ)*h*j*n) :
    ∃ q k : ℕ, (n:ℝ) ≤ 10*t^24*q ∧ t^24*q ≤ (n:ℝ) ∧ k ≤ q ∧
      k ≤ a ∧ 2*q ≤ u ∧ 2*q ≤ v ∧ (n:ℝ) ≤ 128*C*t^48*k := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := by linarith
  let q := ⌊(n:ℝ)/t^24⌋₊
  have hq : t^24*q ≤ (n:ℝ) :=
    (le_div_iff₀' (by positivity : 0 < t^24)).mp (Nat.floor_le (by positivity))
  have hq' : (n:ℝ) ≤ 10*t^24*q := by
    have hlt : (n:ℝ) < ((q:ℝ)+1)*t^24 :=
      (div_lt_iff₀ (by positivity : 0 < t^24)).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, hn, hq]
  have side (u du : ℕ) (hu : (n:ℝ) ≤ C*t^20*((u:ℝ)+du))
      (hdu : (du:ℝ)*t^39 ≤ j*(n:ℝ)) : 2*q ≤ u := by
    have err := costErr (x := 20) (z := 12) hC ht (d := (du:ℝ))
      (Nat.cast_nonneg n) (show (j:ℝ) ≤ 1024*t^12 by linarith) hdu
    have h4 : 4*C ≤ t^4 :=
      (show 4*C ≤ t by linarith).trans (le_self_pow₀ ht1 (by decide))
    have haux : 4*C*t^20*q ≤ (n:ℝ) := by
      calc
        _ ≤ t^4*t^20*q := by gcongr
        _ = t^24*q := by ring
        _ ≤ _ := hq
    have hres : (2:ℝ)*q ≤ u := by
      apply le_of_mul_le_mul_left _ (show 0 < C*t^20 by positivity)
      linarith only [err,hu,haux,Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hres
  refine ⟨q, min a q, hq', hq, min_le_right _ _, min_le_left _ _, side u du hu hdu,
    side v dv hv hdv, ?_⟩
  rcases le_total a q with hle|hle
  · rw [min_eq_left hle]
    have ea := costErr (x := 60) (z := 12) hC ht (d := (da:ℝ))
      (show 0 ≤ (h:ℝ)*n by positivity) (show (h:ℝ) ≤ 1024*t^12 by linarith)
      (by rw [← mul_assoc]; exact hda)
    have hjh : (h:ℝ)*j ≤ 1024*t^24 := by
      calc
        _ ≤ (32*t^12)*(32*t^12) := by gcongr
        _ = _ := by ring
    have eb := costErr (x := 60) (z := 24) hC ht (d := (db:ℝ))
      (show 0 ≤ (h:ℝ)*n by positivity) hjh (by
        calc
          _ ≤ (h:ℝ)*h*j*n := by
            refine le_trans ?_ hdb
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide)) (Nat.cast_nonneg _)
          _ = _ := by ring)
    apply le_of_mul_le_mul_left _ (show 0 < t^12 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n),ea,eb,ha]
  · rw [min_eq_right hle]
    refine hq'.trans ?_
    have h128 : 10 ≤ 128*C := by linarith
    gcongr
    decide

end RoughH
