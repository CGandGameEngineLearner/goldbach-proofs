import Conjectures.Collatz.InverseSublinearBias.Orthogonal

noncomputable section
open Finset
namespace SubBias

/-- u 为零时还允许使用一个已知平方和有界的因子。 -/
def Tester (A u : ℕ) (c : ℕ → ℝ) : Prop :=
  u ≤ 1 ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧ (u = 0 → ∑ i ∈ range A, c i ^ 2 ≤ 1)

def room (A H : ℕ) := ((A:ℝ)+1)*2^H
def cost (A H u k n : ℕ) := room A H ^ (k+1) * ((n:ℝ)+1)^((k+u)/2)

variable {A H k n m u : ℕ} {c y : ℕ → ℝ}

lemma room_ge (A H : ℕ) : (2:ℝ)^H ≤ room A H :=
  le_mul_of_one_le_left (by positivity) (by simp)

lemma room_one (A H : ℕ) : 1 ≤ room A H :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (room_ge A H)

lemma cost_nonneg (A H u k n : ℕ) : 0 ≤ cost A H u k n := by
  unfold cost room
  positivity

lemma test_one (A : ℕ) : Tester A 1 (fun _ => 1) :=
  ⟨le_rfl,fun _ => zero_le_one,fun _ => le_rfl,by simp⟩

lemma normal_test (hs : Sep A H k y) (hk : 0 < k) (hh : 0 < H) :
    Tester A 0 (fun i => ‖amp 1 H (y i)‖/H) := by
  refine ⟨by decide,fun _ => by positivity, fun i => ?_,fun _ => ?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    simpa using amp_bound 1 H (y i)
  · simp_rw [div_pow,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (bessel hs hk)

lemma test_product (ht : Tester A 0 c) (hs : Sep A H k y) (hk : 0 < k) :
    ∑ i ∈ range A, c i * ‖amp 1 H (y i)‖ ≤ H := by
  have v := sum_mul_sq_le_sq_mul_sq (range A) c (fun i => ‖amp 1 H (y i)‖)
  have u := v.trans (mul_le_mul (ht.2.2.2 rfl) (bessel hs hk)
    (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  rw [one_mul] at u
  exact le_of_sq_le_sq u (by positivity)

lemma choose_two (n k : ℕ) : (n.choose k:ℝ) ≤ 2^n := by
  by_cases h : k ≤ n
  · have ht := single_le_sum (s:=range (n+1)) (f:=fun i => n.choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show k < n+1 by omega))
    rw [Nat.sum_range_choose] at ht
    exact_mod_cast ht
  rw [Nat.choose_eq_zero_of_lt (by omega : n<k),Nat.cast_zero]
  positivity

lemma small_block (ht : Tester A u c) (hn : n < H) (k : ℕ) (y : ℕ → ℝ) :
    ∑ i ∈ range A, c i * ‖amp k n (y i)‖ ≤ (n.choose k:ℝ) + cost A H u k n := by
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ ∑ _i ∈ range A, (2:ℝ)^H := by
      apply sum_le_sum
      intro i _
      exact (mul_le_of_le_one_left (by positivity) (ht.2.2.1 i)).trans
        ((amp_bound ..).trans ((choose_two ..).trans (pow_le_pow_right₀ (by norm_num) hn.le)))
    _ ≤ room A H := by
      rw [sum_const,nsmul_eq_mul,card_range,room]
      gcongr
      linarith
    _ ≤ _ := by
      unfold cost
      exact (le_self_pow₀ (room_one A H) (by omega : k+1 ≠ 0)).trans
        (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (room_one A H)) _) (one_le_pow₀ (by simp)))

lemma pow_gap {a b : ℝ} {d : ℕ} (ha : 0 ≤ a) (hb : a+1 ≤ b) (hd : 0 < d) :
    a^d + a^(d-1) ≤ b^d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ,pow_succ,Nat.succ_sub_one,show a^d*a + a^d = a^d*a + a^d*1 by ring,← mul_add]
  exact mul_le_mul (pow_le_pow_left₀ ha (by linarith) _) hb (by linarith) (pow_nonneg (by linarith) _)

lemma cost_rec (A u k m : ℕ) (hH : 0 < H) :
    cost A H u k m + (2:ℝ)^H *
      (if 0 < (k+u)/2 then room A H^k*((m:ℝ)+1)^((k+u)/2-1) else 0)
      ≤ cost A H u k (m+H) := by
  unfold cost
  have hr := room_one A H
  have hr' := show 0 ≤ room A H by linarith
  split
  next h =>
    have hv := pow_gap (by positivity : 0 ≤ (m:ℝ)+1)
      (show (m:ℝ)+1+1 ≤ (↑(m+H:ℕ):ℝ)+1 by push_cast; linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]) h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (pow_nonneg hr' (k+1)))
    rw [mul_add]
    apply add_le_add le_rfl
    rw [← mul_assoc,pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (room_ge ..)
      (pow_nonneg hr' _)) (by positivity)
  next h =>
    rw [show (k+u)/2 = 0 by omega,mul_zero,add_zero,pow_zero,pow_zero]

lemma cost_drop {j t : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (ht : (k-j+t)/2 < (k+u)/2) :
    cost A H t (k-j) n ≤ if 0 < (k+u)/2 then
      room A H^k*((n:ℝ)+1)^((k+u)/2-1) else 0 := by
  rw [ite_eq_left (by omega)]
  unfold cost
  have h := room_one A H
  have : 0 ≤ room A H := by linarith
  exact mul_le_mul (pow_le_pow_right₀ h (by omega)) (pow_le_pow_right₀ (by simp) (by omega))
    (by positivity) (by positivity)

lemma choose_part (H k : ℕ) : (∑ j ∈ range (k+1), (H.choose j:ℝ)) ≤ 2^H := by
  have ht := Nat.sum_range_choose H
  by_cases hk : k ≤ H
  · have e := sum_le_sum_of_subset_of_nonneg (f:=fun j => H.choose j)
      (range_mono (Nat.succ_le_succ hk)) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast e.trans_eq ht
  · have e := sum_subset (f:=fun j => H.choose j)
      (range_mono (show H+1 ≤ k+1 by omega)) (fun j _ hj =>
      Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega))
    exact_mod_cast (e.symm.trans ht).le

lemma Sep.left {j : ℕ} (hs : Sep A H k y) (h : j ≤ k) :
    Sep A H (k-j) (fun i => 3^j*y i) := by
  simpa only [pow_zero,mul_one] using hs.scale (show k-j+j ≤ k by omega) 0

lemma Sep.right {j : ℕ} (hs : Sep A H k y) (h : j ≤ k) (m : ℕ) :
    Sep A H j (fun i => 2^m*y i) := by
  simpa only [pow_zero,one_mul] using hs.scale (show j+0 ≤ k by omega) m

lemma savings (hh : 0 < H) (hs : Sep A H k y) (ht : Tester A u c) (n : ℕ) :
    ∑ i ∈ range A, c i * ‖amp k n (y i)‖ ≤ (n.choose k:ℝ) + cost A H u k n := by
  induction n using Nat.strong_induction_on generalizing k y u c with
  | ind n ih =>
    by_cases hn : n < H
    · exact small_block ht hn ..
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    let E := if 0 < (k+u)/2 then room A H^k*((m:ℝ)+1)^((k+u)/2-1) else 0
    have he : 0 ≤ E := by unfold E room; split <;> positivity
    let F := fun j i => c i * (‖amp (k-j) m (3^j*y i)‖ * ‖amp j H (2^m*y i)‖)
    have each (j : ℕ) (hj : j ∈ range (k+1)) :
        ∑ i ∈ range A, F j i ≤ ((m.choose (k-j):ℝ) * H.choose j +
          E*H.choose j) + if j=0 then cost A H u k m else 0 := by
      have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
      by_cases hz : j = 0
      · subst j
        simp only [F,pow_zero,one_mul,amp_zero,norm_one,mul_one,Nat.sub_zero,
          Nat.choose_zero_right,Nat.cast_one,ite_true]
        exact (ih m (by omega) hs ht).trans
          (add_le_add_left (le_add_of_nonneg_right he) _)
      rw [ite_eq_right hz,add_zero,← add_mul]
      by_cases h1 : j = 1
      · subst j
        have hy := hs.right hjk m
        by_cases hv : u = 0
        · subst u
          calc
            _ ≤ (m.choose (k-1):ℝ) * ∑ i ∈ range A, c i * ‖amp 1 H (2^m*y i)‖ := by
              rw [mul_sum]
              apply sum_le_sum
              intro i _
              unfold F
              rw [mul_left_comm]
              exact mul_le_mul (amp_bound ..) le_rfl
                (mul_nonneg (ht.2.1 _) (norm_nonneg _)) (by positivity)
            _ ≤ _ := by
              rw [Nat.choose_one_right]
              exact mul_le_mul (le_add_of_nonneg_right he)
                (test_product ht hy (by omega))
                (sum_nonneg fun _ _ => mul_nonneg (ht.2.1 _) (norm_nonneg _)) (by positivity)
        have htu := ht.1
        have hv' : (k-1+0)/2 < (k+u)/2 := by omega
        have g := (ih m (by omega) (hs.left hjk) (normal_test hy (by omega) hh)).trans
          (add_le_add le_rfl (cost_drop (by omega) hjk hv'))
        rw [Nat.choose_one_right]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg H))
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        unfold F
        refine (mul_le_of_le_one_left (by positivity) (ht.2.2.1 i)).trans_eq ?_
        field_simp
      have hv' : (k-j+u)/2 < (k+u)/2 := by omega
      have g := (ih m (by omega) (hs.left hjk) ht).trans
        (add_le_add le_rfl (cost_drop (by omega) hjk hv'))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (H.choose j)))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      unfold F
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (amp_bound ..) (mul_nonneg (ht.2.1 _) (norm_nonneg _))
    calc
      _ ≤ ∑ j ∈ range (k+1), ∑ i ∈ range A, F j i := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [amp_split]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ht.2.1 i)).trans_eq ?_
        simp only [mul_sum,norm_mul,F]
      _ ≤ _ := by
        refine (sum_le_sum each).trans ?_
        rw [sum_add_distrib,sum_add_distrib,← choose_split,← mul_sum,sum_ite_eq',
          ite_eq_left (by simp),add_assoc,add_comm (E * _),mul_comm E]
        exact add_le_add le_rfl ((add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (choose_part ..) he)).trans (cost_rec A u k m hh))

theorem joint (hh : 0 < H) (hs : Sep A H k y) (n : ℕ) :
    ∑ i ∈ range A, ‖amp k n (y i)‖ ≤ (n.choose k:ℝ) + cost A H 1 k n := by
  simpa only [one_mul] using savings hh hs (test_one A) n

end SubBias
