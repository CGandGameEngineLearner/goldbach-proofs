import Conjectures.Collatz.InverseSublinearBias.Branch

noncomputable section
open Finset
namespace SubBias

variable {A H k i j l s w t n : ℕ} {y z : ℕ → ℝ}

def pairCost (A H k n : ℕ) := room A H^(k+1)*((n:ℝ)+1)^(k-6)

lemma pairCost_nonneg (A H k n : ℕ) : 0 ≤ pairCost A H k n := by
  unfold pairCost room; positivity

lemma choose_pow (i : ℕ) (hs : s ≤ n) : (s.choose i:ℝ) ≤ ((n:ℝ)+1)^i := by
  have e : (s.choose i:ℝ) ≤ (s:ℝ)^i := by exact_mod_cast Nat.choose_le_pow s i
  exact e.trans (pow_le_pow_left₀ (by positivity) (by linarith [show (s:ℝ) ≤ n by exact_mod_cast hs]) _)

lemma side_long (hH : 0 < H) (hi : 12 ≤ i) (hs : s ≤ n) (ht : t ≤ n)
    (hk : i+l ≤ k) (hy : Sep A H i y) (z : ℕ → ℝ) :
    (∑ a ∈ range A, ‖amp i s (y a)‖ * ‖amp l t (z a)‖) ≤
      (s.choose i:ℝ)*t.choose l + pairCost A H k n := by
  have hu := room_one A H
  have hp := zero_le_one.trans hu
  calc
    _ ≤ (∑ a ∈ range A, ‖amp i s (y a)‖) * (t.choose l:ℝ) := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (amp_bound ..) (norm_nonneg _)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (joint hH hy s) (Nat.cast_nonneg _)).trans ?_
      rw [add_mul]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (choose_pow l ht)
        (cost_nonneg A H 1 i s)).trans ?_)
      unfold cost pairCost
      rw [mul_assoc]
      apply mul_le_mul (pow_le_pow_right₀ hu (by omega)) _ (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by gcongr : (s:ℝ)+1 ≤ (n:ℝ)+1) _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by simp) (by omega)

lemma both_sides (hH : 0 < H) (hk : 28 ≤ k) (hs : s ≤ n) (ht : t ≤ n)
    (he : i+l ≤ k) (hy : Sep A H i y) (hz : Sep A H l z) :
    (∑ a ∈ range A, ‖amp i s (y a)‖ * ‖amp l t (z a)‖) ≤
      (s.choose i:ℝ)*t.choose l + pairCost A H k n := by
  by_cases hi : 12 ≤ i
  · exact side_long hH hi hs ht he hy z
  by_cases hl : 12 ≤ l
  · simpa only [mul_comm] using side_long hH hl ht hs (by omega : l+i ≤ k) hz y
  apply le_add_of_nonneg_of_le (by positivity)
  have h : (A:ℝ) ≤ room A H := by
    unfold room
    exact (show (A:ℝ) ≤ A+1 by linarith).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ ∑ _a ∈ range A, ((n:ℝ)+1)^i*((n:ℝ)+1)^l :=
      sum_le_sum fun _ _ => mul_le_mul ((amp_bound ..).trans (choose_pow i hs))
        ((amp_bound ..).trans (choose_pow l ht)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← pow_add,pairCost]
      exact mul_le_mul (h.trans (le_self_pow₀ (room_one A H) (by omega)))
        (pow_le_pow_right₀ (by simp) (by omega)) (by positivity)
        (pow_nonneg (zero_le_one.trans (room_one ..)) _)

/-- 在长度 w 的窗口内只有一个选中位置时，cut i 给出相位模和的扣减。 -/
def Window (A k s w : ℕ) (y : ℕ → ℝ) (cut : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ cut i) ∧ ∀ i < k, ∀ a,
    a < A → ‖amp 1 w (3^(k-i-1)*(2^s*y a))‖ ≤ w - cut i

def chunk (k s w t i j : ℕ) (x : ℝ) : ℂ :=
  amp i s (3^(k-i)*x) * (amp j w (3^(k-i-j)*(2^s*x)) *
    amp (k-i-j) t (2^w*(2^s*x)))

lemma amp_window (k s w t : ℕ) (x : ℝ) :
    amp k (s+w+t) x = ∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1), chunk k s w t i j x := by
  rw [Nat.add_assoc,amp_split']
  apply sum_congr rfl
  intro i _
  rw [amp_split' (k-i) w t,mul_sum]
  rfl

variable {cut : ℕ → ℝ}

lemma win_bound (hA : 0 < A) (hH : 0 < H) (hk : 28 ≤ k)
    (hy : Sep A H k y) (hw : Window A k s w y cut) (t : ℕ)
    (hi : i ≤ k) (hj : j ≤ k-i) :
    (∑ a ∈ range A, ‖chunk k s w t i j (y a)‖) ≤
      ((s.choose i:ℝ)*t.choose (k-i-j)) * (w.choose j - (if j=1 then cut i else 0)) +
        pairCost A H k (s+w+t) * 2^w := by
  let m : ℝ := w.choose j - (if j=1 then cut i else 0)
  have hm (a : ℕ) (ha : a ∈ range A) :
      ‖amp j w (3^(k-i-j)*(2^s*y a))‖ ≤ m := by
    unfold m
    split
    next h =>
      subst j
      rw [Nat.choose_one_right]
      exact hw.2 i (by omega) a (mem_range.mp ha)
    · rw [sub_zero]; exact amp_bound ..
  have hm0 := (norm_nonneg _).trans (hm 0 (mem_range.mpr hA))
  have hm1 : m ≤ 2^w := by
    unfold m
    refine (sub_le_self _ ?_).trans (choose_two w j)
    split
    · exact hw.1 _
    · exact le_rfl
  have h1 : Sep A H i (fun a => 3^(k-i)*y a) := by
    simpa only [pow_zero,mul_one] using hy.scale (show i+(k-i) ≤ k by omega) 0
  have h2 : Sep A H (k-i-j) (fun a => 2^w*(2^s*y a)) := by
    simp_rw [← mul_assoc,← pow_add]
    exact hy.right (by omega) _
  refine le_trans ?_ (b:=((s.choose i:ℝ)*t.choose (k-i-j) + pairCost A H k (s+w+t))*m) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (both_sides hH hk (by omega : s ≤ s+w+t)
      (by omega) (by omega) h1 h2) hm0)
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    rw [chunk,norm_mul,norm_mul,← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hm a ha) (by positivity)
  · rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 (pairCost_nonneg ..))

def bonus (k s t : ℕ) (cut : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, (s.choose i:ℝ)*t.choose (k-i-1)*cut i

lemma bonus_sum (k s t : ℕ) (cut : ℕ → ℝ) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1),
      ((s.choose i:ℝ)*t.choose (k-i-j)) * (if j=1 then cut i else 0)) =
      bonus k s t cut := by
  rw [sum_range_succ]
  simp only [mul_ite,mul_zero,sum_ite_eq',Nat.sub_self,zero_add,mem_range,lt_self_iff_false,
    ite_false,add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [ite_eq_left (by omega)]

lemma choices_sum (k s w t : ℕ) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1),
      ((s.choose i:ℝ)*t.choose (k-i-j)) * w.choose j) = (s+w+t).choose k := by
  rw [Nat.add_assoc,choose_split' k s]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm w t,choose_split,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem window_sum (hA : 0 < A) (hH : 0 < H) (hk : 28 ≤ k)
    (hy : Sep A H k y) (hw : Window A k s w y cut) (t : ℕ) :
    (∑ a ∈ range A, ‖amp k (s+w+t) (y a)‖) + bonus k s t cut ≤
      ((s+w+t).choose k:ℝ) + ((k:ℝ)+1)^2 * (pairCost A H k (s+w+t) * 2^w) := by
  let R := pairCost A H k (s+w+t) * 2^w
  have hr : 0 ≤ R := mul_nonneg (pairCost_nonneg ..) (by positivity)
  have ht : (∑ a ∈ range A, ‖amp k (s+w+t) (y a)‖) ≤
      ∑ i ∈ range (k+1), ∑ j ∈ range (k-i+1), ∑ a ∈ range A, ‖chunk k s w t i j (y a)‖ := by
    simp_rw [sum_comm (s:=range (k- _ +1)) (t:=range A)]
    rw [sum_comm (s:=range (k+1))]
    apply sum_le_sum
    intro a _
    rw [amp_window]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
  have hu := ht.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    win_bound hA hH hk hy hw t (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,choices_sum,bonus_sum] at hu
  have hv : (∑ i ∈ range (k+1), ∑ _j ∈ range (k-i+1), R) ≤ ((k:ℝ)+1)^2 * R := by
    calc
      _ ≤ ∑ _i ∈ range (k+1), ∑ _j ∈ range (k+1), R :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => hr)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]; ring
  unfold R at hv
  linarith only [hu,hv]

end SubBias
