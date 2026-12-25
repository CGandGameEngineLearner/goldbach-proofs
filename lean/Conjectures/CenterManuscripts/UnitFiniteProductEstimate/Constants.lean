import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Products

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Real
variable {s d q : ℕ}

lemma log_cube {a : ℝ} (ha : 1 ≤ a) : log a ^ 3 ≤ 27 * a := by
  have ha0 : 0 < a := by linarith
  have hh : log a ≤ 3 * exp (log a / 3) := by linarith [add_one_le_exp (log a / 3)]
  refine (pow_le_pow_left₀ (log_nonneg ha) hh 3).trans_eq ?_
  rw [mul_pow, ← exp_nat_mul]
  norm_num
  rw [show (3:ℝ) * (log a / 3) = log a by ring, exp_log ha0]

lemma log2d (hd : 0 < d) : 1/2 ≤ log (2*(d:ℝ)) :=
  half_log_two.trans (log_le_log (by norm_num) (by
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith))

lemma N_pos (s : ℕ) (hd : 0 < d) : 0 < N s d := by unfold N; positivity

lemma exp_big (hs : 2 ≤ s) : (1024:ℝ)^(s+1) ≤ exp (((s:ℝ)+1)*(6*s+5)) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h : (1024:ℝ) ≤ exp (6*s+5) := by
    calc (1024:ℝ) = 2^(10:ℕ) := by norm_num
      _ ≤ (exp 1)^(10:ℕ) := pow_le_pow_left₀ (by norm_num) exp_ge_two _
      _ ≤ exp (6*s+5) := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by push_cast; linarith)
  refine (pow_le_pow_left₀ (by norm_num) h (s+1)).trans_eq ?_
  rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one]

lemma M_lower (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    (1024:ℝ)^(s+1) * (d:ℝ)^(3*s) * (q:ℝ) ≤ M s d q := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hx := exp_big hs
  have hl := log2d hd
  unfold M
  refine mul_le_mul ?_ (le_self_pow₀ hq' (Nat.succ_ne_zero _)) (by positivity) (by positivity)
  calc
    _ ≤ exp (((s:ℝ)+1)*(6*s+5)) * (d:ℝ)^(3*s) * (2 * log (2*(d:ℝ))) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity))
        (by linarith : 1 ≤ 2 * log (2*(d:ℝ))) (by norm_num) (by positivity)).trans' (by simp)
    _ = _ := by ring

lemma Nq_le_M (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) :
    N s d * q ≤ M s d q := by
  refine le_trans ?_ (M_lower hs hd hq)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [N, mul_pow, ← pow_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (pow_le_pow_right₀ hd' (by omega)) (by positivity) (by positivity)) (by positivity)
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) (by norm_num : (64:ℝ) ≤ 1024) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

lemma J_le_M (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) : J s d ≤ M s d q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hl := log_pos (twice_gt hd)
  have h1 := log_cube (by linarith : 1 ≤ 3*(d:ℝ))
  have h2 : (2:ℝ)^(2*s+1) * 81 ≤ 2 * exp (((s:ℝ)+1)*(6*s+5)) := by
    calc
      _ = (4:ℝ)^s * 162 := by rw [pow_succ, pow_mul]; norm_num; ring
      _ ≤ (1024:ℝ)^s * 1024 := by gcongr <;> norm_num
      _ = (1024:ℝ)^(s+1) := (pow_succ _ _).symm
      _ ≤ _ := (exp_big hs).trans (by linarith [exp_pos (((s:ℝ)+1)*(6*s+5))])
  have h3 : (d:ℝ)^(2*s+1+1) ≤ (d:ℝ)^(3*s) := pow_le_pow_right₀ hd' (by omega)
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul h2 h3 (by positivity) (by positivity)) hl.le
  unfold J M
  refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq'))
  rw [mul_pow]
  rw [pow_succ _ (2*s+1)] at h4
  linarith only [h4]

/-- Reserve an explicit power of the degree for the small exponent range. -/
lemma A_lower (hs : 2 ≤ s) (hd : 0 < d) :
    (65536:ℝ) * 16^(s-1) * (d:ℝ)^4 * s * N s d ≤ A s d := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hroot : 1 ≤ sqrt s := by simpa using sqrt_le_sqrt hs'
  have hl := log2d hd
  have hl' : 1/2 ≤ log (2*(s:ℝ)*d) := hl.trans
    (log_le_log (by positivity) (by nlinarith))
  have hpow : (1024 * (d:ℝ)^2)^(s+1) ≤ (16*exp 1*d)^(2*(s+1)) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [exp_ge_two]) (sq_nonneg _)
  calc
    _ ≤ (1024 * (d:ℝ)^2)^(s+1) * s * 1 * (1/2) * (1/2) := by
      rw [show s+1 = s-1+2 by omega, pow_add, mul_pow _ _ (s-1), N, mul_pow _ _ (s-1),
        show (1024:ℝ) = 16*64 by norm_num, mul_pow _ _ (s-1)]
      ring_nf
      gcongr
      norm_num
    _ ≤ A s d := by
      unfold A
      exact mul_le_mul (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity))
          hroot zero_le_one (by positivity)) hl' (by norm_num) (by positivity))
        hl (by norm_num) (by positivity)

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
