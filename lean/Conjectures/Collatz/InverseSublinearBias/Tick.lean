import Conjectures.Collatz.InverseSublinearBias.Chord

noncomputable section
open Finset
namespace SubBias

def Tick (v : ℝ) (t : ℕ) := 1/4 ≤ 2^t*|v| ∧ 2^t*|v| ≤ 1/2

variable {v x p : ℝ} {t s h i r m : ℕ}

lemma tick_exists (hv : 0 < |v|) (hu : |v| ≤ 1/2) :
    ∃ t, Tick v t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4)/|v|) (by norm_num : (1:ℝ) < 2)
  have ht : ∃ i : ℕ, 1/4 ≤ 2^i*|v| := ⟨n,((div_lt_iff₀ hv).mp hn).le⟩
  refine ⟨Nat.find ht,Nat.find_spec ht,?_⟩
  by_cases he : Nat.find ht = 0
  · rw [he,pow_zero,one_mul]; exact hu
  have h1 := lt_of_not_ge (Nat.find_min ht (by omega : Nat.find ht-1 < Nat.find ht))
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ht),pow_succ]
  linarith only [h1]

lemma Tick.mono (ht : Tick v t) (hs : s ≤ t) : |(2:ℝ)^s*v| ≤ 1/2 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^s)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (abs_nonneg _)).trans ht.2

lemma Tick.time_bound (ht : Tick (residual x) t) (hx : Level m x) : t ≤ 2*m := by
  obtain ⟨⟨i,hi⟩,hn⟩ := hx
  have hv : ((round (2*x):ℤ)*3^m-i) ≠ 0 := by
    intro h
    apply hn (round (2*x))
    apply mul_right_cancel₀ (by positivity : (3:ℝ)^m ≠ 0)
    rw [hi]
    exact_mod_cast (sub_eq_zero.mp h).symm
  have he : 1 ≤ |residual x| *3^m := by
    have t1 := integer_abs_one hv
    push_cast at t1
    rw [← hi,← sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3^m)] at t1
    exact t1
  have g : (2:ℝ)^t ≤ 2^(2*m) := by
    rw [pow_mul]
    calc
      _ ≤ (2:ℝ)^t*(|residual x| *3^m) := le_mul_of_one_le_right (by positivity) he
      _ ≤ 1*3^m := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp g

lemma Level.tick (hx : Level m x) : ∃ t, Tick (residual x) t :=
  tick_exists (abs_pos.mpr (sub_ne_zero.mpr (hx.2 _).symm)) (residual_bound x)

lemma near_round {z : ℤ} (he : |(z:ℝ)-2*x| ≤ 1/2) :
    |residual x| = |(z:ℝ)-2*x| := by
  apply le_antisymm
  · rw [residual,abs_sub_comm,abs_sub_comm (z:ℝ)]
    exact round_le _ _
  · have t1 := far_small he le_rfl (z-round (2*x))
    rw [show (z:ℝ)-2*x-↑(z-round (2*x))=residual x by unfold residual; push_cast; ring] at t1
    exact t1

lemma primary_residual (ht : Tick (residual x) t) (hh : h ≤ t)
    (hi : Primary r (round (2*x)) i) :
    |residual (branch r h x i)| = 2^h*|residual x|/3^r := by
  obtain ⟨b,hb⟩ := hi
  have he : (↑(2^h*b:ℤ):ℝ)-2*branch r h x i = 2^h*residual x/3^r := by
    have e := congrArg (Int.cast : ℤ → ℝ) hb
    push_cast at e
    unfold branch root residual
    push_cast
    field_simp
    linear_combination -e
  have hu : |(↑(2^h*b:ℤ):ℝ)-2*branch r h x i| = 2^h*|residual x|/3^r := by
    rw [he,abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^r),abs_mul,
      abs_of_pos (by positivity : 0 < (2:ℝ)^h)]
  refine (near_round ?_).trans hu
  rw [hu]
  have hm := ht.mono hh
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^h)] at hm
  exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hm

lemma primary_time (hr : 1 ≤ r) (ht : Tick (residual x) t) (hh : h ≤ t)
    (hi : Primary r (round (2*x)) i) (hs : Tick (residual (branch r h x i)) s) :
    t ≤ s+h ∧ s+h ≤ t+2*r := by
  unfold Tick at hs
  rw [primary_residual ht hh hi,← mul_div_assoc,← mul_assoc,← pow_add] at hs
  have g := (le_div_iff₀ (by positivity : (0:ℝ)<3^r)).mp hs.1
  have f := (div_le_iff₀ (by positivity : (0:ℝ)<3^r)).mp hs.2
  constructor
  · by_contra! u
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u.le)
      (abs_nonneg (residual x))
    linarith only [g,e,ht.2,le_self_pow₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : r ≠ 0)]
  · by_contra! u
    have e := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show t+2*r+1 ≤ s+h by omega))
      (abs_nonneg (residual x))
    rw [pow_succ,pow_add,pow_mul] at e
    have g' := mul_le_mul_of_nonneg_right ht.1 (by positivity : (0:ℝ) ≤ (2^2:ℝ)^r)
    have e' := pow_lt_pow_left₀ (by norm_num : (3:ℝ) < 2^2) (by norm_num) (by omega : r ≠ 0)
    have hbad : (0:ℝ) < 0 := by linear_combination e + f + 2*g' + e'/2
    exact (lt_irrefl _ hbad)

end SubBias
