import Conjectures.Collatz.BasinAnchor.Occupation

open Finset
noncomputable section
namespace AnchorFusion

def mag (x : St) : ℝ := (|x.c| : ℤ) / (3:ℝ)^x.k
def size (x : St) : ℝ := Real.sqrt (mag x)
def potential (x : St) : ℝ := rho^x.k * size x

lemma mag_nn (x : St) : 0 ≤ mag x := by unfold mag; positivity
lemma size_nn (x : St) : 0 ≤ size x := Real.sqrt_nonneg _
lemma potential_nn (x : St) : 0 ≤ potential x :=
  mul_nonneg (pow_nonneg rho_pos.le _) (size_nn x)

lemma mag_mul (x : St) : mag x * (3:ℝ)^x.k = (|x.c| : ℤ) := by
  rw [mag,div_mul_cancel₀ _ (by positivity)]

lemma mag_left (x : St) : mag (left x) ≤ mag x / 2 + 1 := by
  have p : (1:ℝ) ≤ 3^x.k := one_le_pow₀ (by norm_num)
  have m := mag_mul x
  rw [mag,div_le_iff₀ (by positivity)]
  by_cases he : x.c % 2 = 0
  · have h : (2:ℤ) * |x.c/2| ≤ |x.c| := by simp only [abs_eq_max_neg]; omega
    have hr : (2:ℝ) * (|(x.c/2:ℤ)| : ℤ) ≤ (|x.c| : ℤ) := by exact_mod_cast h
    simp only [left,he,ite_true]
    linarith only [m,p,hr]
  · have h : (2:ℤ) * |(3*x.c+1)/2| ≤ 3*|x.c| + 1 := by simp only [abs_eq_max_neg]; omega
    have hr : (2:ℝ) * (|(3*x.c+1)/2| : ℤ) ≤ 3*(|x.c| : ℤ) + 1 := by exact_mod_cast h
    simp only [left,he,ite_false,pow_succ]
    linarith only [m,p,hr]

lemma mag_right (x : St) : mag (right x) ≤ 3*mag x / 2 + 1 := by
  have p : (1:ℤ) ≤ 3^x.k := one_le_pow₀ (by norm_num)
  have p' : (1:ℝ) ≤ 3^x.k := one_le_pow₀ (by norm_num)
  have m := mag_mul x
  rw [mag,div_le_iff₀ (by positivity)]
  by_cases he : x.c % 2 = 0
  · have h : (2:ℤ) * |(3*x.c+1-3^x.k)/2| ≤ 3*|x.c| + 3^x.k := by simp only [abs_eq_max_neg]; omega
    have hr : (2:ℝ) * (|(3*x.c+1-3^x.k)/2| : ℤ) ≤ 3*((|x.c| : ℤ):ℝ) + 3^x.k := by
      exact_mod_cast h
    simp only [right,he,ite_true]
    linarith only [m,p',hr]
  · by_cases hz : x.k = 0
    · have h : (2:ℤ) * |(1-3*x.c)/2| ≤ 3*|x.c| + 1 := by simp only [abs_eq_max_neg]; omega
      have hr : (2:ℝ) * (|(1-3*x.c)/2| : ℤ) ≤ 3*(|x.c| : ℤ) + 1 := by exact_mod_cast h
      simp only [right,he,ite_false,hz,ite_true,pow_one]
      rw [hz,pow_zero,mul_one] at m
      linarith only [m,hr,mag_nn x]
    · have p0 : (1:ℤ) ≤ 3^(x.k-1) := one_le_pow₀ (by norm_num)
      have p1 : (1:ℝ) ≤ 3^(x.k-1) := one_le_pow₀ (by norm_num)
      have h : (2:ℤ) * |(x.c-3^(x.k-1))/2| ≤ |x.c| + 3^(x.k-1) + 1 := by simp only [abs_eq_max_neg]; omega
      have hr : (2:ℝ) * (|(x.c-3^(x.k-1))/2| : ℤ) ≤ ((|x.c| : ℤ):ℝ) + 3^(x.k-1) + 1 := by
        exact_mod_cast h
      have e : (3:ℝ)^x.k = 3^(x.k-1) * 3 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [e] at m
      have same (k : ℕ) (c : ℤ) : |(pack k c).c| = |c| := by
        unfold pack
        split <;> simp
      simp only [right,he,ite_false,hz,same]
      change _ ≤ _ * (3:ℝ)^(x.k-1)
      linarith only [m,hr,p1]

lemma sq_size (x : St) : (size x)^2 = mag x := Real.sq_sqrt (mag_nn _)

lemma size_bounds (x : St) :
    size (left x) ≤ 71/100 * size x + 1 ∧ size (right x) ≤ 123/100 * size x + 1 := by
  constructor
  · apply (sq_le_sq₀ (size_nn _) (by have := size_nn x; positivity)).mp
    rw [sq_size]
    nlinarith only [mag_left x,sq_size x,size_nn x,sq_nonneg (size x)]
  · apply (sq_le_sq₀ (size_nn _) (by have := size_nn x; positivity)).mp
    rw [sq_size]
    nlinarith only [mag_right x,sq_size x,size_nn x,sq_nonneg (size x)]

lemma size_step (x : St) : av size x ≤ 97/100 * size x + 1 := by
  rw [av]
  linarith only [(size_bounds x).1,(size_bounds x).2]

lemma potential_step (x : St) :
    1/100 * potential x + av potential x ≤ 2 * weight x + potential x := by
  by_cases hx : x.k = 0 ∧ x.c = 0
  · rcases x with ⟨k,c⟩
    obtain ⟨rfl,rfl⟩ := hx
    norm_num [av,potential,left,right,weight,live,size,mag]
  have hl : live x = 1 := by simp [live,hx]
  have hr (y : St) (h : x.k ≤ y.k+1) :
      rho * potential y ≤ rho^x.k * size y := by
    unfold potential
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one rho_pos.le rho_le h) (size_nn _)
  have up := hr (left x) (move_level x).2.2.1
  have dn := hr (right x) (move_level x).2.2.2
  have h := mul_le_mul_of_nonneg_left (size_step x) (pow_nonneg rho_pos.le x.k)
  have hp := potential_nn x
  have hpw := pow_nonneg rho_pos.le x.k
  rw [weight,hl,mul_one,av]
  have h' : rho * potential (left x) + rho * potential (right x) ≤
      2 * (97/100 * potential x + rho^x.k) := by
    rw [av] at h
    unfold potential
    unfold potential at up dn
    linarith only [h,up,dn]
  change 99/100 * potential (left x) + 99/100 * potential (right x) ≤ _ at h'
  linarith only [h',hp,hpw]

lemma potential_cost (n : ℕ) (x : St) :
    cost n potential x ≤ 61000000 * budget n x + 100 * potential x := by
  have h := cost_drift n (fun y => 1/100 * potential y) (fun y => 2 * weight y)
    potential x potential_nn potential_step
  rw [cost_scale,cost_scale] at h
  linarith only [h,weight_cost n x,one_le_budget n x]

lemma size_after (n : ℕ) (x : St) :
    ev n size x ≤ rho^n * size x + 100 := by
  induction n with
  | zero => rw [ev,pow_zero]; linarith
  | succ n ih =>
    have h := ev_mono (f := av size) (g := fun y => 97/100 * size y + 1) size_step n x
    rw [ev_plus,ev_scale,ev_const] at h
    rw [ev_add n 1,pow_succ]
    change ev n (av size) x ≤ _
    have hp := ev_nn size_nn n x
    change _ ≤ rho^n * (99/100) * size x + 100
    linarith only [h,ih,hp]

end AnchorFusion
end
