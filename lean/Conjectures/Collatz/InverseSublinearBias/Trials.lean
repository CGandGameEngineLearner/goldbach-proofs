import Conjectures.Collatz.InverseSublinearBias.Kernel

noncomputable section
open Finset
namespace SubBias

/-- 在 n 次试验后尚未出现第 r 次成功的概率。 -/
def rest (p : ℝ) (n r : ℕ) := ∑ i ∈ range r, bp p n i

variable {r n m h j : ℕ} {p : ℝ}

lemma prob_zero (p : ℝ) (r : ℕ) : prob p r 0 = 0 := by simp [prob,ways]

lemma prob_succ (p : ℝ) (r h : ℕ) : prob p (r+1) (h+1) = p * bp p h r := by
  simp only [prob,wt,ways,bp,Nat.succ_ne_zero,ite_false,Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero,pow_succ p]
  ring

lemma rest_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (n r : ℕ) : 0 ≤ rest p n r :=
  sum_nonneg fun _ _ => bp_nonneg hp hq ..

lemma rest_mono (hp : 0 ≤ p) (hq : p ≤ 1) (n : ℕ) (h : r ≤ m) :
    rest p n r ≤ rest p n m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => bp_nonneg hp hq ..

lemma rest_le (hp : 0 ≤ p) (hq : p ≤ 1) (n r : ℕ) : rest p n r ≤ 1 :=
  (rest_mono hp hq n (Nat.le_add_left r (n+1))).trans_eq (bp_sum_extend p (by omega))

lemma rest_rec (p : ℝ) (n r : ℕ) :
    rest p (n+1) (r+1) = p * rest p n r + (1-p)*rest p n (r+1) := by
  unfold rest
  rw [sum_range_succ',sum_range_succ' (f:=bp p n)]
  simp only [bp_rec,bp_zero,pow_succ,sum_add_distrib,← mul_sum]
  ring

lemma rest_drop (p : ℝ) (n r : ℕ) :
    rest p (n+1) (r+1) = rest p n (r+1) - prob p (r+1) (n+1) := by
  rw [rest_rec,prob_succ,rest,rest,sum_range_succ]
  ring

lemma rest_anti (hp : 0 ≤ p) (hq : p ≤ 1) (h : m ≤ n) (r : ℕ) :
    rest p n r ≤ rest p m r := by
  cases r with
  | zero => simp [rest]
  | succ r =>
    induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => rw [rest_drop]; exact (sub_le_self _ (prob_nonneg hp hq ..)).trans ih

lemma rest_mul (hp : 0 ≤ p) (hq : p ≤ 1) (n m r : ℕ) :
    rest p (n+m) r ≤ rest p n r * rest p m r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp [rest]
    | succ r =>
      have e : rest p 0 (r+1) = 1 := bp_sum_extend _ (by omega)
      rw [e,Nat.add_zero,mul_one]
  | succ m ih =>
    cases r with
    | zero => simp [rest]
    | succ r =>
      rw [← Nat.add_assoc,rest_rec,rest_rec p m,mul_add,mul_left_comm (rest p n (r+1)) p,
        mul_left_comm (rest p n (r+1)) (1-p)]
      exact add_le_add (mul_le_mul_of_nonneg_left ((ih r).trans
        (mul_le_mul_of_nonneg_right (rest_mono hp hq n (by omega)) (rest_nonneg hp hq ..))) hp)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hq))

lemma prob_sum (p : ℝ) (hr : 0 < r) (n : ℕ) :
    ∑ h ∈ range (n+1), prob p r h = 1 - rest p n r := by
  cases r with
  | zero => omega
  | succ r =>
    induction n with
    | zero =>
      have e : rest p 0 (r+1) = 1 := bp_sum_extend _ (by omega)
      simp [prob_zero,e]
    | succ n ih => rw [sum_range_succ,ih,rest_drop]; ring

lemma prob_le (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (n : ℕ) :
    ∑ h ∈ range (n+1), prob p r h ≤ 1 :=
  (prob_sum p hr n).trans_le (sub_le_self _ (rest_nonneg hp hq ..))

lemma prob_interval (p : ℝ) (hr : 0 < r) (h : m ≤ n) :
    ∑ j ∈ Ico (m+1) (n+1), prob p r j = rest p m r - rest p n r := by
  rw [sum_Ico_eq_sub _ (by omega),prob_sum p hr,prob_sum p hr]
  ring

lemma rest_markov (hp : 0 ≤ p) (hq : p ≤ 1) (n r : ℕ) :
    (r:ℝ)*(1-rest p n r) ≤ n*p := by
  by_cases h : r ≤ n
  · rw [show 1-rest p n r = ∑ i ∈ Ico r (n+1), bp p n i by
      rw [sum_Ico_eq_sub _ (by omega),bp_sum]; rfl, mul_sum,← bp_mean]
    refine le_trans (b:=∑ i ∈ Ico r (n+1), (i:ℝ)*bp p n i) ?_ ?_
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_Ico.mp hi).1) (bp_nonneg hp hq ..)
    · exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
        (fun _ _ _ => mul_nonneg (by positivity) (bp_nonneg hp hq ..))
  · rw [rest,bp_sum_extend p (by omega),sub_self,mul_zero]; positivity

lemma prob_up (p : ℝ) (hr : 0 < r) (h : ℕ) :
    p*h*prob p r h = (r:ℝ)*prob p (r+1) (h+1) := by
  cases h with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_mul,prob_succ,bp_lt p hr]
    ring
  | succ h =>
    cases r with
    | zero => omega
    | succ r =>
      rw [prob_succ,prob_succ,Nat.cast_succ,Nat.cast_succ]
      linear_combination -p * bp_mul p h r

lemma prob_second (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (n : ℕ) :
    (∑ h ∈ range (n+1), (p*h)^2 * prob p r h) ≤ (r:ℝ)*(r+1) := by
  have up (j : ℕ) (hj : 0 < j) (n : ℕ) :
      ∑ h ∈ range (n+1), p*h*prob p j h ≤ j := by
    simp_rw [prob_up p hj]
    rw [← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    have e := prob_le hp hq (Nat.succ_pos j) (n+1)
    rwa [sum_range_succ',prob_zero,add_zero] at e
  calc
    _ ≤ (r:ℝ) * ∑ h ∈ range (n+1), p*(↑(h+1:ℕ):ℝ)*prob p (r+1) (h+1) := by
      rw [mul_sum]
      apply sum_le_sum
      intro h _
      rw [sq,mul_assoc,prob_up p hr,mul_left_comm]
      gcongr
      · exact prob_nonneg hp hq ..
      · omega
    _ ≤ _ := by
      have e := up (r+1) (by omega) (n+1)
      rw [sum_range_succ',prob_zero,mul_zero,add_zero,Nat.cast_succ r] at e
      exact mul_le_mul_of_nonneg_left e (by positivity)

lemma prob_tilt (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (n : ℕ) :
    (∑ h ∈ range (n+1), prob p r h * (1+p/2)^h) ≤ 4^r := by
  have ht : 0 < 1-p := by linarith
  have hq' : p/2 ≤ 1 := by linarith
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 4^r)
    (prob_le (by positivity) hq' hr n))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  by_cases hh : r ≤ h
  · unfold prob wt
    rw [mul_right_comm,show (1+p/2)^h = (1+p/2)^r*(1+p/2)^(h-r) by
      rw [← pow_add,Nat.add_sub_of_le hh],← mul_assoc (4^r),
      mul_mul_mul_comm (p^r),← mul_pow,← mul_pow,← mul_assoc (4^r),← mul_pow]
    gcongr ?_^_ * ?_^_ * _
    · exact ways_nonneg ..
    · nlinarith
    · nlinarith
  · cases h with
    | zero => simp [prob_zero]
    | succ h =>
      cases r with
      | zero => omega
      | succ r => rw [prob_succ,prob_succ,bp_lt p (by omega : h < r),bp_lt _ (by omega : h < r)]; simp

end SubBias
