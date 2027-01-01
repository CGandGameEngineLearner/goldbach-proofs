import Mathlib

noncomputable section
namespace GLim.Perturbation

variable {m n : ℕ} {a u B R s A η : ℝ}

lemma power_lower (hm : 0 < m) (hn : m ≤ n) (hu : 0 ≤ u) :
    (u/m)^m ≤ (1+u/n)^n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hp := hm'.trans_le hn'
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ u/n by linarith [show (0:ℝ) ≤ u/n by positivity])
    (show (1:ℝ) ≤ n/(m:ℝ) from (one_le_div hm').mpr hn')
  rw [show (n:ℝ)/m * (u/n) = u/m by field_simp] at h
  refine (pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_left zero_le_one).trans h) m).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hm'.ne',Real.rpow_natCast]

lemma tail_weight (hn : m+1 ≤ n) (hu : 0 ≤ u) (hb : B^2*((m:ℝ)+1)^(m+1) ≤ u)
    (hs : s^2 ≤ B^2*u^m) (ha : a^2*(1+u/n) = 1) :
    a^n*s ≤ 1 := by
  have hi := power_lower (Nat.succ_pos m) hn hu
  rw [Nat.cast_succ,Nat.succ_eq_add_one,div_pow] at hi
  have hh : s^2 ≤ (1+u/n)^n := by
    refine hs.trans (le_trans ?_ hi)
    rw [le_div_iff₀ (by positivity : 0 < ((m:ℝ)+1)^(m+1)),pow_succ u]
    linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hu m)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,one_pow,← pow_mul,mul_comm n,pow_mul]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [← mul_pow,ha,one_pow]

lemma log_one_add_lower (hu : 0 ≤ u) : u-u^2 ≤ Real.log (1+u) := by
  have hp : 0 < 1+u := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hh : (1+u)⁻¹ ≤ 1-u+u^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [pow_nonneg hu 3]
  linarith

lemma ratio_bound (hn : 0 < n) (hu : 0 ≤ u) (ha : 0 < a) (he : a^2*(1+u/n) = 1)
    (hη : u^2 ≤ 2*η*n) :
    1 ≤ a^n*Real.exp (u/2) ∧ a^n*Real.exp (u/2) ≤ Real.exp η := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := congrArg Real.log he
  have ht : 0 ≤ u/n := by positivity
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_one] at h
  norm_num at h
  have hh : (n:ℝ)*(u/n)^2 ≤ 2*η := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hη hn'.le]
  have he' : (n:ℝ)*(u/n) = u := by field_simp
  have hl := mul_le_mul_of_nonneg_left (log_one_add_lower ht) hn'.le
  have hr := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1+u/n by positivity)) hn'.le
  rw [← Real.exp_log (show 0 < a^n by positivity),Real.log_pow,← Real.exp_add,
    Real.one_le_exp_iff, Real.exp_le_exp]
  constructor <;> linarith only [hl,hr,hh,he',congrArg (fun x => (n:ℝ)*x) h]

def tolerance (A η : ℝ) := Real.log (1+η/(A+1))

lemma tolerance_pos (hA : 0 ≤ A) (hη : 0 < η) : 0 < tolerance A η :=
  Real.log_pos (by linarith [show 0 < η/(A+1) by positivity])

lemma local_weight (hn : 0 < n) (hu : 0 ≤ u) (ha : 0 < a) (he : a^2*(1+u/n) = 1)
    (hA : 0 ≤ A) (hη : 0 < η) (hs : 0 ≤ s) (hs' : s*Real.exp (-u/2) ≤ A)
    (hb : u^2 ≤ 2*tolerance A η*n) :
    s*Real.exp (-u/2) ≤ a^n*s ∧ a^n*s ≤ s*Real.exp (-u/2) + η := by
  obtain ⟨hl,hr⟩ := ratio_bound hn hu ha he hb
  rw [tolerance,Real.exp_log (by positivity)] at hr
  have hx : a^n*s = a^n*Real.exp (u/2)*(s*Real.exp (-u/2)) := by
    rw [mul_mul_mul_comm,← Real.exp_add,show u/2 + -u/2 = 0 by ring,Real.exp_zero,mul_one]
  rw [hx]
  refine ⟨le_mul_of_one_le_left (by positivity) hl,?_⟩
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ s*Real.exp (-u/2))).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (show s*Real.exp (-u/2) ≤ A+1 by linarith) (by positivity : 0 ≤ η/(A+1))).trans_eq ?_)
  exact div_mul_cancel₀ _ (by positivity)

def cutoff (m : ℕ) (B R : ℝ) := max (max 1 (2*R)) (B^2*((m:ℝ)+1)^(m+1))

theorem all_weight (hn : m+1 ≤ n) (hu : 0 ≤ u) (ha : 0 < a)
    (he : a^2*(1+u/n) = 1) (hA : 0 ≤ A) (hη : 0 < η) (hs : 0 ≤ s)
    (hs' : s*Real.exp (-u/2) ≤ A) (h₁ : 1 ≤ u → s^2 ≤ B^2*u^m)
    (hb : cutoff m B R ^ 2 ≤ 2*tolerance A η*n) :
    a^n*s ≤ A+1+η ∧ (u ≤ 2*R → |a^n*s - s*Real.exp (-u/2)| ≤ η) := by
  have hR : 2*R ≤ cutoff m B R := (le_max_right _ _).trans (le_max_left _ _)
  rcases le_total u (cutoff m B R) with h|h
  · have hh := local_weight (Nat.succ_pos m |>.trans_le hn) hu ha he hA hη hs hs'
      ((pow_le_pow_left₀ hu h 2).trans hb)
    refine ⟨by linarith [hh.2], fun _ => ?_⟩
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  have hB : B^2*((m:ℝ)+1)^(m+1) ≤ u := (le_max_right _ _).trans h
  have ht := tail_weight hn hu hB (h₁ ((le_max_left _ _).trans ((le_max_left _ _).trans h))) he
  refine ⟨by linarith,fun h' => ?_⟩
  have hh := local_weight (Nat.succ_pos m |>.trans_le hn) hu ha he hA hη hs hs'
    ((pow_le_pow_left₀ hu (h'.trans hR) 2).trans hb)
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2]

end GLim.Perturbation
end
