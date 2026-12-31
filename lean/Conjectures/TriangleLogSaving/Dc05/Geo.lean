import Conjectures.TriangleLogSaving.Dc05.Defs

open Real
namespace Wdg

private theorem geoLog {y z n : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ n)
    (hn : n < 2*y) (hl : 100 ≤ log y) (hm : y*(1+1/(log y)^2) ≤ n) :
    100 ≤ log z ∧ 0 ≤ log (n/y)/6 ∧ log (n/y)/6 ≤ 1/8 ∧
    1 ≤ 12*(log z)^2*(log (n/y)/6) := by
  have hlz := log_le_log hy hyz
  have h1 : 1 ≤ n/y := (one_le_div hy).mpr (hyz.trans hz)
  have h2 : n/y ≤ 2 := (div_le_iff₀ hy).mpr hn.le
  have hp := log_nonneg h1
  have ha := log_le_log (by linarith : 0 < n/y) h2
  refine ⟨hl.trans hlz, by positivity, by linarith [log_two_lt_d9], ?_⟩
  have hb := log_le_sub_one_of_pos (by exact inv_pos.mpr (by linarith) : 0 < (n/y)⁻¹)
  rw [log_inv] at hb
  have hc := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ n/y)
  rw [sub_mul, inv_mul_cancel₀ (by linarith : n/y ≠ 0), one_mul] at hc
  have hd := mul_le_mul_of_nonneg_right h2 hp
  have he := (le_div_iff₀ hy).mpr (by rw [mul_comm]; exact hm :
    (1+1/(log y)^2)*y ≤ n)
  have hf : 1 ≤ 2*log (n/y)*(log y)^2 :=
    (div_le_iff₀ (by nlinarith : 0 < (log y)^2)).mp (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ log y) hlz 2) hp]

private theorem geoRound (m : ℕ) (hm : 0 < m) :
    Real.sqrt m ≤ (↑((m-1).sqrt+1 : ℕ) : ℝ) ∧
    (↑((m-1).sqrt+1 : ℕ) : ℝ) ≤ Real.sqrt m + 1 := by
  have h1 := Nat.lt_succ_sqrt' (m-1)
  rw [Nat.succ_eq_add_one] at h1
  have h2 := Nat.sqrt_le' (m-1)
  constructor
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by exact_mod_cast (show m ≤ ((m-1).sqrt+1)^2 by omega)⟩
  · push_cast
    apply add_le_add_left
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast h2.trans (Nat.sub_le m 1)

private theorem geoCube {n y v t : ℝ} (hn : 0 < n) (hy : 0 < y) (hv : 0 < v)
    (ht : 0 < t) (h : v^2*t = n) (e : y = t^3) :
    (v * exp (-(log (n/y)/6)))^3 = n := by
  have he : exp (-(log (n/y)/6)) ^ 6 = y/n := by
    rw [← Real.exp_nat_mul, show (↑(6:ℕ) : ℝ) * -(log (n/y)/6) = -log (n/y) by ring,
      exp_neg, exp_log (by positivity), inv_div]
  have heq : ((v * exp (-(log (n/y)/6)))^3)^2 = n^2 := by
    rw [← pow_mul, show 3*2 = 6 by decide, mul_pow, he, e, ← h]
    field_simp
  exact (sq_eq_sq₀ (by positivity) hn.le).mp heq

private theorem geoSize {v t n y z : ℝ} (hv : 0 < v) (ht : 0 < t)
    (h : v^2*t = n) (e : y = t^3) (hl : 100 ≤ log y)
    (hy : y ≤ z) (hz : z ≤ n) (hn : n < 2*y) :
    z ≤ (v/2)^4 ∧ 100 ≤ v := by
  have ht' : 100 ≤ t := by
    by_contra! hh
    rw [e, log_pow] at hl
    have hc : log t ≤ log (2^7) := log_le_log ht (by linarith)
    rw [log_pow] at hc
    norm_num at hl hc
    linarith [log_two_lt_d9]
  have hvt : t^2 ≤ v^2 := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  have htv : t ≤ v := by nlinarith
  refine ⟨?_, ht'.trans htv⟩
  have ht4 := mul_le_mul_of_nonneg_right (show 32 ≤ t by linarith) (pow_nonneg ht.le 3)
  have hv4 := pow_le_pow_left₀ ht.le htv 4
  linarith

theorem geometry {K Y Z N : ℕ} (hK : 4 ≤ K) (hY : Y = 8^K)
    (hy : Y ≤ Z) (hn : N < 2*Y) (hz : Z ≤ N) (hu : 8*N ≤ 9*Z)
    (hl : 100 ≤ log Y) (he : Even N) (hm : (Y:ℝ)*(1+1/(log Y)^2) ≤ (N:ℝ)) :
    let X := N/2
    let D := (2^(K-1)*X-1).sqrt + 1
    let d := Real.sqrt ((2:ℝ)^(K-1)*X)
    Geo Z N D X ((X:ℝ)/d) d (log ((N:ℝ)/Y)/6) := by
  intro X D d
  have yp : 0 < Y := by rw [hY]; positivity
  have np : 0 < N := by omega
  have half : N = 2*X := (Nat.mul_div_cancel' (even_iff_two_dvd.mp he)).symm
  have xp : 0 < X := by omega
  have hr : (N:ℝ) = 2*X := by exact_mod_cast half
  have dp : 0 < d := by unfold d; positivity
  have ds : d^2 = (2:ℝ)^(K-1)*X := Real.sq_sqrt (by positivity)
  have vp : 0 < (X:ℝ)/d := by positivity
  have pr := div_mul_cancel₀ (X:ℝ) dp.ne'
  have v2 : ((X:ℝ)/d)^2 * 2^K = N := by
    rw [div_pow, ds, hr, show (2:ℝ)^K = 2^(K-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]]
    field_simp
  have ty : (Y:ℝ) = ((2:ℝ)^K)^3 := by
    rw [hY, Nat.cast_pow, show (↑(8:ℕ):ℝ) = 2^3 by norm_num, pow_right_comm]
  have yr : (Y:ℝ) ≤ Z := by exact_mod_cast hy
  have zr : (Z:ℝ) ≤ N := by exact_mod_cast hz
  have nr : (N:ℝ) < 2*Y := by exact_mod_cast hn
  obtain ⟨large, pos, tiny, lower⟩ := geoLog (by positivity) yr zr nr hl hm
  obtain ⟨big, wide⟩ := geoSize vp (by positivity) v2 ty hl yr zr nr
  have rd := geoRound (2^(K-1)*X) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at rd
  refine ⟨he, hz, hu, large, hr, vp, pr, big, wide, ?_, rd.1, rd.2, pos, tiny, lower,
    geoCube (by positivity) (by positivity) vp (by positivity) v2 ty⟩
  have h2 : (2:ℝ) ≤ 2^(K-1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ K-1)
  rw [← mul_div_assoc, div_le_iff₀ dp, ← sq, ds]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

end Wdg
