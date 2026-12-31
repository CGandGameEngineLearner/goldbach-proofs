import Conjectures.TriangleLogSaving.Lc13.Defs

open Finset Filter
open scoped Topology
namespace LeafD

open Real

private theorem log_floor (m x : ℕ) (hm : 2 ≤ m) :
    (Nat.log m (x+1) : ℝ) * log m ≤ log ((x:ℝ) + 1) := by
  have h1 : (0:ℝ) < m := by positivity
  have h2 : (m:ℝ) ^ Nat.log m (x+1) ≤ (x:ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self m (Nat.succ_ne_zero x)
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h2

theorem small_log (m s : ℕ) (hm : 1 ≤ m) (h : m ≤ Nat.log 2 (s+1) + 1) :
    log m ≤ log (2/log 2) + log (log (2 + (s:ℝ))) := by
  have h1 : 0 < log 2 := log_pos (by norm_num)
  have h2 : 0 < log (2 + (s:ℝ)) := log_pos (by linarith [(Nat.cast_nonneg (α := ℝ) s)])
  have h3 := log_le_log (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ 2 + (s:ℝ) by simp)
  have h4 := (log_floor 2 s le_rfl).trans (log_le_log (by positivity) (by linarith :
    (s:ℝ)+1 ≤ 2 + (s:ℝ)))
  push_cast at h4
  have h5 : (m:ℝ) ≤ (Nat.log 2 (s+1) : ℝ) + 1 := by exact_mod_cast h
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith [mul_le_mul_of_nonneg_right h5 h1.le]

theorem tend_log_err (C : ℝ) :
    Tendsto (fun n : ℕ => (C + 2 * log (log (n:ℝ))) / log (n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have a := (tendsto_const_nhds (x := C)).div_atTop h
  simpa [add_div,mul_div_assoc,Function.comp_def] using a.add (e.const_mul 2)

theorem upper_log0 {N s u : ℕ} (hn : 16 ≤ N) (hu : 1 ≤ u) (hs : s ≤ (N+2)^u) :
    log (log (2+(s:ℝ))) ≤ log 2 + log (u:ℝ) + log (log (N:ℝ)) := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h2 : 0 < log (N:ℝ) := log_pos hN
  have hh : 2+s ≤ (N^2)^u := by
    calc
      _ ≤ 3*(N+2)^u := by
        have : 0 < (N+2)^u := by positivity
        omega
      _ ≤ 3^u*(N+2)^u := by
        apply Nat.mul_le_mul_right
        simpa using (Nat.pow_le_pow_right (show 0 < 3 by decide) hu)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) u
  have hcast : 2+(s:ℝ) ≤ ((N:ℝ)^2)^u := by exact_mod_cast hh
  have hx := log_le_log (by positivity) hcast
  rw [Real.log_pow,Real.log_pow] at hx
  rw [← log_mul (by norm_num) (by positivity), ← log_mul (by positivity) (by positivity)]
  apply log_le_log (log_pos (by linarith [Nat.cast_nonneg (α := ℝ) s]))
  push_cast at hx
  linarith

noncomputable def level (m N : ℕ) := Nat.log m (D N + 1) + 1
noncomputable def budget (m d N : ℕ) := d ^ level m N * (Nat.log 2 (N+1) + 2)

theorem room (N : ℕ) (hn : 16 ≤ N) : D N ≤ N := by
  unfold D
  have a := Nat.sqrt_le' (N/2)
  nlinarith [Nat.div_le_self N 2]

private theorem level_bound {N m : ℕ} (hn : 16 ≤ N) (hm : 2 ≤ m) :
    (level m N:ℝ) * log m ≤ log (N:ℝ)/2 + log 2 + log m := by
  have hD : (D N)^2 ≤ N := (Nat.sqrt_le' (N/2)).trans (Nat.div_le_self _ _)
  have hh : (D N+1)^2 ≤ 2^2*N := by
    by_cases hd : D N = 0
    · rw [hd]; omega
    nlinarith
  have e : ((D N:ℝ) + 1)^2 ≤ 2^2*(N:ℝ) := by exact_mod_cast hh
  have h := log_le_log (by positivity) e
  rw [log_pow, Real.log_mul (by norm_num) (by positivity),log_pow] at h
  unfold level
  push_cast at h ⊢
  linarith [log_floor m (D N) hm]

private theorem bits_bound {N : ℕ} (hn : 16 ≤ N) :
    log ((Nat.log 2 (N+1):ℝ)+2) ≤ log (4 / log 2) + log (log (N:ℝ)) := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hx : 0 < log (N:ℝ) := log_pos (by linarith)
  have hu : 0 < log 2 := log_pos (by norm_num)
  have e := log_le_log (show (0:ℝ)<2 by norm_num) h
  have u := (log_floor 2 N le_rfl).trans (log_le_log (by positivity)
    (show (N:ℝ) + 1 ≤ 2 * N by linarith))
  rw [log_mul (by norm_num) (by positivity)] at u
  push_cast at u
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  linarith

noncomputable def loss (m d : ℕ) : ℝ :=
  log 2 + (log 2 + log m) * (log d / log m) + log (4/log 2)

theorem estimate {N m d s : ℕ} (hn : 16 ≤ N) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hs : s ≤ (N+2) ^ budget m d N) :
    log (log (2+(s:ℝ))) / log N ≤
      (log d / log m) / 2 + (loss m d + 2 * log (log N)) / log N := by
  have hm' : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hn' : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 1 ≤ budget m d N := Nat.succ_le_of_lt (by unfold budget; positivity)
  have h := upper_log0 hn hu hs
  unfold budget at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, log_mul
    (by positivity) (by positivity), log_pow] at h
  have hd' := Real.log_natCast_nonneg d
  have z := mul_le_mul_of_nonneg_right (level_bound hn hm) (div_nonneg hd' hm'.le)
  rw [show (level m N:ℝ) * log m * (log d / log m) = level m N * log d by
    field_simp] at z
  rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn']
  unfold loss
  linarith [bits_bound hn]

end LeafD
