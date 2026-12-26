import Conjectures.Collatz.InverseGridSplit.Radius.Bounds

/- For 0 ≤ d ≤ 2k the ratio of binomial coefficients grows by
  (k²+d+1)/(k²+d+1-k) in one step. Sum logarithms to obtain a
  uniform approximation by exp(d/k). -/
noncomputable section
namespace IGRID
open Real

def ratio (k d : ℕ) := (((k^2+d).choose k):ℝ) / ((k^2).choose k:ℝ)
def scale (k : ℕ) := exp 4 / (k:ℝ)

variable {k d : ℕ}

theorem scale_nonneg (k : ℕ) : 0 ≤ scale k := by unfold scale; positivity

theorem base_pos (k : ℕ) : 0 < ((k^2).choose k:ℝ) := by
  exact_mod_cast Nat.choose_pos (show k ≤ k^2 by nlinarith)

theorem shift_pos (k d : ℕ) : 0 < ((k^2+d).choose k:ℝ) := by
  exact (base_pos k).trans_le (by exact_mod_cast Nat.choose_le_add (k^2) d k)

theorem ratio_pos (k d : ℕ) : 0 < ratio k d :=
  div_pos (shift_pos _ _) (base_pos _)

private theorem log_shift (k d : ℕ) :
    log (ratio k (d+1)) = log (ratio k d) +
      log (((k^2+d+1:ℕ):ℝ) / ((k^2+d+1-k:ℕ):ℝ)) := by
  have hn : k ≤ k^2+d := by nlinarith
  have hp : 0 < ((k^2+d+1-k:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k^2+d+1-k)
  have eq : ratio k (d+1) = ratio k d *
      (((k^2+d+1:ℕ):ℝ) / ((k^2+d+1-k:ℕ):ℝ)) := by
    unfold ratio
    rw [← Nat.add_assoc,div_mul_div_comm,← div_div,div_right_comm]
    have he := Nat.choose_mul_succ_eq (k^2+d) k
    have hh : (((k^2+d).choose k):ℝ) * ((k^2+d+1:ℕ):ℝ) =
        (((k^2+d+1).choose k):ℝ) * ((k^2+d+1-k:ℕ):ℝ) := by exact_mod_cast he
    rw [hh,mul_div_cancel_right₀ _ hp.ne']
  rw [eq,log_mul (ratio_pos _ _).ne' (by positivity)]

private theorem log_fraction {t a : ℝ} (ha : 2 ≤ a) (ht : a^2 ≤ t)
    (hu : t ≤ a^2+2*a) :
    1/(a+2) ≤ log (t/(t-a)) ∧ log (t/(t-a)) ≤ 1/(a-1) := by
  have hp : 0 < a := by linarith
  have hq : 0 < a-1 := by linarith
  have hv : 0 < t-a := by nlinarith
  have hw : 0 < t := by linarith
  have hs : 0 < t/(t-a) := by positivity
  constructor
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos hs)
    rw [inv_div]
    field_simp
    linarith
  · refine (log_le_sub_one_of_pos hs).trans ?_
    field_simp
    linarith

theorem log_bounds (hk : 2 ≤ k) (hd : d ≤ 2*k) :
    (d:ℝ)/(k+2) ≤ log (ratio k d) ∧ log (ratio k d) ≤ (d:ℝ)/(k-1) := by
  induction d with
  | zero => simp [ratio,div_self (base_pos k).ne']
  | succ d ih =>
    specialize ih (by omega)
    have hl : k ≤ k^2+d+1 := by nlinarith
    have he := log_fraction (t:=((k^2+d+1:ℕ):ℝ)) (a:=(k:ℝ))
      (by exact_mod_cast hk) (by exact_mod_cast (by omega : k^2 ≤ k^2+d+1))
      (by exact_mod_cast (by omega : k^2+d+1 ≤ k^2+2*k))
    rw [log_shift,Nat.cast_sub hl,Nat.cast_succ,add_div,add_div ((d:ℝ)) 1 ((k:ℝ)-1)]
    exact ⟨add_le_add ih.1 he.1,add_le_add ih.2 he.2⟩

private theorem upper_both (hk : 2 ≤ k) (hd : d ≤ 2*k) :
    log (ratio k d) ≤ 4 ∧ (d:ℝ)/k ≤ 4 ∧
    |log (ratio k d) - (d:ℝ)/k| ≤ 4/(k:ℝ) := by
  obtain ⟨hl,hu⟩ := log_bounds hk hd
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (d:ℝ) ≤ 2*k := by exact_mod_cast hd
  have hp : 0 < (k:ℝ) := by linarith
  have hq : 0 < (k:ℝ)-1 := by linarith
  refine ⟨hu.trans ((div_le_iff₀ hq).mpr (by linarith)),
    (div_le_iff₀ hp).mpr (by linarith),abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_trans (b:=(d:ℝ)/(k+2)-d/k) (by field_simp;linarith) (sub_le_sub hl le_rfl)
  · exact le_trans (sub_le_sub hu (le_refl ((d:ℝ)/k))) (by field_simp;linarith)

private theorem one_sided {a b : ℝ} (ha : a ≤ 4) :
    exp a - exp b ≤ exp 4 * |a-b| := by
  have hs := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,sub_add_cancel] at hs
  calc
    _ ≤ exp a * (a-b) := by linarith
    _ ≤ exp a * |a-b| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _)

theorem exp_lip {a b : ℝ} (ha : a ≤ 4) (hb : b ≤ 4) :
    |exp a - exp b| ≤ exp 4 * |a-b| := by
  have h := one_sided (b:=a) hb
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith only [h],one_sided ha⟩

theorem ratio_approx (hk : 2 ≤ k) (hd : d ≤ 2*k) :
    ratio k d ≤ exp 4 ∧ |ratio k d - exp ((d:ℝ)/k)| ≤ 4*scale k := by
  obtain ⟨ha,hb,he⟩ := upper_both hk hd
  have hh := exp_lip ha hb
  rw [exp_log (ratio_pos _ _)] at hh
  refine ⟨(log_le_iff_le_exp (ratio_pos _ _)).mp ha,
    hh.trans ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_)⟩
  unfold scale
  ring

end IGRID
end
