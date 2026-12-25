import Conjectures.Collatz.BasinAnchor.Crossing

open Finset
noncomputable section
namespace AnchorFusion

def slope (m z : ℕ) : ℝ := (3:ℝ)^(Q m z) / 2^m
def amp (m z : ℕ) := Real.sqrt (slope m z)
def factor (b : ℕ) := Real.sqrt ((3:ℝ)^b/2)

lemma amp_step (m z : ℕ) :
    amp (m+1) z = amp m z * factor (U m z % 2) := by
  unfold amp slope factor
  rw [Q_step,pow_add,pow_succ,mul_div_mul_comm,Real.sqrt_mul (by positivity)]

lemma factor_pair (u v : ℕ) (e : u % 2 + v % 2 = 1) :
    factor (u % 2) + factor (v % 2) ≤ 2*rho := by
  have h0 : factor 0 ≤ 71/100 := by rw [factor,Real.sqrt_le_iff]; norm_num
  have h1 : factor 1 ≤ 123/100 := by rw [factor,Real.sqrt_le_iff]; norm_num
  unfold rho
  rcases (by omega : u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0) with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] <;> linarith only [h0,h1]

lemma amp_pair (m z : ℕ) :
    amp (m+1) z + amp (m+1) (z+2^m) ≤ 2*rho * amp m z := by
  have h := label_shift m z 1
  simp only [mul_one] at h
  have e : amp m (z+2^m) = amp m z := by simp only [amp,slope,h.1]
  have hp : (3:ℕ)^(Q m z) % 2 = 1 := by exact_mod_cast three_rem (Q m z)
  rw [amp_step,amp_step,e,← mul_add,mul_comm (2*rho)]
  refine mul_le_mul_of_nonneg_left (factor_pair _ _ ?_) (Real.sqrt_nonneg _)
  rw [h.2]
  omega

lemma amp_sum (m i : ℕ) :
    ∑ x ∈ range (2^m), amp m (x+i) ≤ 2^m * rho^m := by
  induction m with
  | zero => simp [amp,slope,Q]
  | succ m ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
    calc
      _ ≤ ∑ x ∈ range (2^m), 2*rho * amp m (x+i) := by
        refine sum_le_sum fun x _ => ?_
        rw [show 2^m+x+i = x+i+2^m by omega]
        exact amp_pair _ _
      _ ≤ _ := by
        rw [← mul_sum,pow_succ,pow_succ]
        have h := mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rho_pos.le)
        linarith only [h]

lemma late_bound (m l x : ℕ) :
    ((late m l x).card : ℝ) ≤ ∑ i ∈ range l, Real.sqrt l * amp m (x+i) := by
  classical
  unfold late
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split
  next h =>
    rw [Nat.cast_one,amp,← Real.sqrt_mul (by positivity)]
    apply Real.one_le_sqrt.mpr
    rw [slope,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm]
    have e : 2^m < 3^(Q m (x+i)) * l := Nat.lt_of_not_ge h
    exact_mod_cast e.le
  next =>
    rw [Nat.cast_zero,amp]
    positivity

lemma mean_shapes (m l : ℕ) (hl : 0 < l)
    (h : (l:ℝ) * Real.sqrt l * rho^m ≤ 1) :
    (∑ x ∈ range (2^m), ((shapes m l x).card : ℝ)) ≤
      2^m * (((m:ℝ)+1)*(m+2)+1) := by
  have lateAll : (∑ x ∈ range (2^m), ((late m l x).card : ℝ)) ≤ 2^m := by
    calc
      _ ≤ ∑ x ∈ range (2^m), ∑ i ∈ range l, Real.sqrt l * amp m (x+i) :=
        sum_le_sum fun _ _ => late_bound _ _ _
      _ ≤ ∑ _i ∈ range l, Real.sqrt l * (2^m * rho^m) := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (amp_sum _ _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)]
  calc
    _ ≤ ∑ x ∈ range (2^m), (((m:ℝ)+1)*(m+2) + (late m l x).card) := by
      refine sum_le_sum fun x _ => ?_
      exact_mod_cast shapes_card (m := m) (x := x) hl
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      push_cast
      linarith only [lateAll]

end AnchorFusion
end
