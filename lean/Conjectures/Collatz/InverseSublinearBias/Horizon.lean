import Conjectures.Collatz.InverseSublinearBias.Potential

noncomputable section
open Finset
namespace SubBias

def reach (r : ℕ) := 8*growth r + 2*r + 1
def horizon (r : ℕ) := 2*(reach r+1)+1
def tau (p : ℝ) (t : ℕ) := 1+p*t

variable {r t s n j l m N : ℕ} {p x y D S : ℝ}

lemma tau_ge (hp : 0 ≤ p) (t : ℕ) : 1 ≤ tau p t := le_add_of_nonneg_right (by positivity)
lemma tau_pos (hp : 0 ≤ p) (t : ℕ) : 0 < tau p t := zero_lt_one.trans_le (tau_ge hp t)
lemma reach_one (r : ℕ) : 1 ≤ reach r := by
  unfold reach; linarith [growth_ge r,Nat.cast_nonneg (α:=ℝ) r]
lemma horizon_pos (r : ℕ) : 0 < horizon r := by unfold horizon; linarith [reach_one r]

lemma scale_length (hp : 0 < p) (hq : p ≤ 1) (hst : s ≤ t) (ht : t ≤ 2*s) (r : ℕ) :
    ∃ l : ℕ, 2*r*l ≤ t ∧ tau p t ≤ horizon r*((l:ℝ)+1) ∧
      (4*growth r)^l ≤ (1+p/2)^s := by
  let b := ⌈reach r / p⌉₊
  let l := s/b
  have hv := zero_lt_one.trans_le (reach_one r)
  have h1 : reach r ≤ b*p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega,Nat.cast_zero,zero_mul] at h1
    linarith
  have h2 : ((b:ℝ)-1)*p < reach r := (lt_div_iff₀ hp).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
  have h3 : b*l ≤ s := Nat.mul_div_le s b
  have h4 : s < b*(l+1) := (Nat.div_lt_iff_lt_mul hb).mp (show s/b < l+1 by exact Nat.lt_succ_self l)
    |>.trans_eq (Nat.mul_comm _ _)
  have h5 : 2*r ≤ b := by
    have he : 2*(r:ℝ) ≤ b := by
      unfold reach at h1
      nlinarith [growth_ge r,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast he
  refine ⟨l,(Nat.mul_le_mul_right l h5).trans (h3.trans hst),?_,?_⟩
  · have h6 : (t:ℝ) ≤ 2*(b*((l:ℝ)+1)) := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left 2 h4.le)
    unfold tau horizon
    linarith only [mul_le_mul_of_nonneg_left h6 hp.le,
      mul_le_mul_of_nonneg_right (show (b:ℝ)*p ≤ reach r+1 by linarith) (by positivity : 0 ≤ (l:ℝ)+1),
      Nat.cast_nonneg (α:=ℝ) l]
  · have hg := growth_ge r
    have h6 := one_add_mul_le_pow (show -2 ≤ p/2 by linarith) b
    have h7 : 4*growth r ≤ (1+p/2)^b := by
      unfold reach at h1
      linarith [Nat.cast_nonneg (α:=ℝ) r]
    refine (pow_le_pow_left₀ (by have := zero_le_one.trans hg; positivity) h7 l).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) h3

lemma square_length (l : ℕ) : ((l:ℝ)+1)^2 ≤ 4^l := by
  have e := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) l
  norm_num at e
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma U_close (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hc : Close s x y)
    (hl : (4*growth r)^l ≤ (1+p/2)^s) (hj : j ≤ l) (n : ℕ) :
    U p r n j x ≤ U p r n j y + 1/((l:ℝ)+1)^2 := by
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+p/2)^s)
  refine (smooth hp hq hr n j hc).trans ?_
  have hg := growth_ge r
  have hg' := zero_le_one.trans hg
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  rw [mul_pow,mul_comm] at hl
  exact (mul_le_mul (pow_le_pow_right₀ hg hj) (square_length l)
    (by positivity) (by positivity)).trans hl

lemma V_head (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hD : (r:ℝ) ≤ D)
    (hs : Safe p D r n N) (hy : Level r y) (hc : Close s x y)
    (hl : (4*growth r)^l ≤ (1+p/2)^s) (hj : j ≤ l) (hn : j ≤ N) :
    V p r n j (r+D) x ≤ 6*D^2 := by
  have hd : 1 ≤ D := (show (1:ℝ) ≤ r by exact_mod_cast hr).trans hD
  have hd' := zero_le_one.trans hd
  have hj' : (j:ℝ) ≤ l := by exact_mod_cast hj
  let C := ((r:ℝ)+D)*((l:ℝ)+1)/((l:ℝ)+1)^2
  have ht : (j+1:ℝ)*C ≤ r+D := by
    unfold C
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),pow_two,← mul_assoc,mul_comm (j+1:ℝ)]
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (by positivity : 0 ≤ ((r:ℝ)+D)*(l+1))]
  have hu := hs.mono hp.le hq.le hd' hn r y hy
  calc
    _ ≤ V p r n j (r+D) y + ∑ _ ∈ range (j+1), C := by
      rw [V,V,← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      have hil : (i:ℝ) ≤ l := by exact_mod_cast hij.trans hj
      refine (mul_le_mul_of_nonneg_left (U_close hp hq hr hc hl (hij.trans hj) n)
        (by positivity)).trans ?_
      rw [mul_add]
      apply add_le_add le_rfl
      unfold C
      rw [← mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) l]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
      nlinarith only [hu,ht,hd,hD,mul_nonneg (sub_nonneg.mpr hD)
        (by positivity : 0 ≤ 3*D+r),sq_nonneg (D-1)]

end SubBias
