import Conjectures.TriangleLogSaving.Da09.Defs

namespace Lad

private theorem scaleCube {K : ℕ} {h V n : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hp : 0 < n) (hv : 0 ≤ V) (he : V^2 * 2^K = n)
    (hm : (8:ℝ)^K * (1+10000*h) ≤ n) : n < ((1-150*h)*V)^3 := by
  have hb : 1-900*h ≤ (1-150*h)^6 := by
    have b := one_add_mul_le_pow (show -2 ≤ -(150*h) by linarith) 6
    norm_num at b
    linarith
  have hc : 1 < (1-150*h)^6 * (1+10000*h) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hb (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  have hd : V^6 * 8^K = n^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm 3 K, pow_mul]
    rw [show V^6 = (V^2)^3 by ring, ← mul_pow, he]
  have hf : (8:ℝ)^K < (1-150*h)^6 * n := by
    calc
      _ < 8^K * ((1-150*h)^6 * (1+10000*h)) := lt_mul_of_one_lt_right (by positivity) hc
      _ = (1-150*h)^6 * (8^K * (1+10000*h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  by_contra! hbad
  have hp' : 0 ≤ 1-150*h := by linarith
  have hg := pow_le_pow_left₀ (by positivity) hbad 2
  have hi := mul_lt_mul_of_pos_left hf (show 0 < n^2 by positivity)
  have hj := mul_le_mul_of_nonneg_right hg (show 0 ≤ (8:ℝ)^K by positivity)
  linarith only [hi, hj, congrArg (fun z => (1-150*h)^6*z) hd]

theorem scale {Y N K : ℕ} {h : ℝ} (hk : 1 ≤ K) (hy : 1024 ≤ Y)
    (hn : Y ≤ N) (hu : 4*N ≤ 5*Y) (he : Even N)
    (hh : 0 < h) (hs : h*K ≤ 1/100000)
    (hm : (8:ℝ)^K * (1+10000*h) ≤ N) (hz : 100000000 ≤ Y) (ht : 1 ≤ h^4 * Y) :
    ∃ (V d : ℝ) (D : ℕ), 200 ≤ V ∧ d = 2^(K-1)*V ∧ d ≤ D ∧ (D:ℝ) ≤ d+1 ∧
    V*d = (N:ℝ)/2 ∧ (Y:ℝ) ≤ (V/2)^4 ∧ 1 ≤ h*V ∧ (N:ℝ) < ((1-150*h)*V)^3 ∧
    2^(K-1)*(N/2) ≤ D^2 ∧ D^2 < 2^K*(N/2) ∧ 2*D < N/2 := by
  have hn' : (Y:ℝ) ≤ N := by
    have hwin : Y ≤ N ∧ 4*N ≤ 5*Y := ⟨hn, hu⟩
    exact_mod_cast hwin.1
  have hz' : (100000000:ℝ) ≤ Y := by exact_mod_cast hz
  have hp : 0 < (N:ℝ) := by
    have hY : 0 < Y := lt_of_lt_of_le (by decide) hy
    have hN : 0 < N := hY.trans_le hn
    exact_mod_cast hN
  have hs' : h ≤ 1/100000 :=
    (le_mul_of_one_le_right hh.le (show (1:ℝ) ≤ K by exact_mod_cast hk)).trans hs
  let V := Real.sqrt (N / (2:ℝ)^K)
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hv2 : V^2 * 2^K = (N:ℝ) := by
    unfold V
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hc := scaleCube hh hs' hp hv hv2 hm
  have hv3 : (N:ℝ) < V^3 := by
    apply hc.trans_le
    apply pow_le_pow_left₀ (mul_nonneg (by linarith) hv)
    exact mul_le_of_le_one_left hv (by linarith)
  have hvb : 200 ≤ V := by
    by_contra! h
    linarith [pow_le_pow_left₀ hv h.le 3]
  have hy4 : (Y:ℝ) ≤ (V/2)^4 := by
    linarith only [hn', hv3, mul_le_mul_of_nonneg_right hvb (show 0 ≤ V^3 by positivity),
      show 0 ≤ V^3 by positivity]
  have hvh : 1 ≤ h*V := by
    by_contra! hbad
    have hb := pow_le_pow_left₀ (by positivity) hbad.le 4
    linarith only [hb, ht, mul_le_mul_of_nonneg_left hy4 (show 0 ≤ h^4 by positivity)]
  let d := 2^(K-1)*V
  let D := ⌈d⌉₊
  have hdl : d ≤ (D:ℝ) := Nat.le_ceil _
  have hd : 200 ≤ d := hvb.trans (le_mul_of_one_le_left hv (one_le_pow₀ (by norm_num)))
  have hdu : (D:ℝ) ≤ d+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ d)).le
  have hK : (2:ℝ)^K = 2^(K-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hprod : V*d = (N:ℝ)/2 := by
    rw [hK] at hv2
    unfold d
    linarith
  have half : ((N/2 : ℕ):ℝ) = N/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp he)
  have hd2 : (2:ℝ)^(K-1)*((N/2 : ℕ):ℝ) = d^2 := by
    rw [half, ← hprod]
    unfold d
    ring
  refine ⟨V,d,D,hvb,rfl,hdl,hdu,hprod,hy4,hvh,hc,?_,?_,?_⟩
  · exact_mod_cast hd2.trans_le (pow_le_pow_left₀ (by linarith) hdl 2)
  · have hlt : (D:ℝ)^2 < 2^K*((N/2 : ℕ):ℝ) := by
      rw [hK, mul_right_comm, hd2]
      nlinarith [pow_le_pow_left₀ (by positivity) hdu 2]
    exact_mod_cast hlt
  · have hlt : 2*(D:ℝ) < ((N/2 : ℕ):ℝ) := by
      rw [half, ← hprod]
      nlinarith
    exact_mod_cast hlt

end Lad
