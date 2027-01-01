import Conjectures.TriangleLogSaving.Mv04.MassSplit
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

lemma little_power (C a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ^ k ≤ (n:ℝ)^a := by
  have ev := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).const_mul_left C).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev] with n hn
  have h : |C * Real.log n ^ k| ≤ |(n:ℝ)^a| := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul] using hn
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] at h
  exact (le_abs_self _).trans h

lemma power_move {n p k : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n)
    (hk : 1 ≤ k) (hc : n ≤ (2*p*k)^12) :
    ((p*n:ℕ):ℝ)^(1/200:ℝ) * (k:ℝ)^(-(1/2:ℝ)+1/200) ≤
      (2*p:ℝ) * (n:ℝ)^(-(1/40:ℝ)) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp1 : 1 ≤ (2*p:ℝ) := by exact_mod_cast (show 1 ≤ 2*p by omega)
  have hn' : 0 < (n:ℝ) := by positivity
  have hp' : 0 < (2*p:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hsmall : ((p*n:ℕ):ℝ)^(1/200:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
    have h : ((p*n:ℕ):ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show p*n ≤ n^2 by rw [sq];exact Nat.mul_le_mul_right _ hpn)
    apply (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/200)).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num
  have hbig : (n:ℝ)^(1/12:ℝ) ≤ (2*p:ℝ)*k := by
    have e : (n:ℝ) ≤ ((2*p:ℝ)*k)^12 := by exact_mod_cast hc
    apply (Real.rpow_le_rpow hn'.le e (by norm_num : (0:ℝ) ≤ 1/12)).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let a : ℝ := -(1/2:ℝ)+1/200
  have h : (k:ℝ)^a ≤ (2*p:ℝ) * ((n:ℝ)^(1/12:ℝ))^a := by
    calc
      _ = (2*p:ℝ)^(-a) * ((2*p:ℝ)*k)^a := by
        rw [Real.mul_rpow hp'.le hk'.le,← mul_assoc,← Real.rpow_add hp',neg_add_cancel,
          Real.rpow_zero,one_mul]
      _ ≤ _ := mul_le_mul (by
          simpa using Real.rpow_le_rpow_of_exponent_le hp1 (show -a ≤ 1 by unfold a;norm_num))
        (Real.rpow_le_rpow_of_nonpos (by positivity) hbig (by unfold a;norm_num))
        (by positivity) hp'.le
  refine (mul_le_mul hsmall h (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
  apply mul_le_mul_of_nonneg_left _ hp'.le
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold a; norm_num)

def MobLaw (n : ℕ) : Prop :=
  ∀ p k : ℕ, 1 ≤ p → p ≤ n → n ≤ k^12 →
    |T1 (p*n) (k/p)| ≤ (2*p:ℝ) / Real.log n ^ 8

theorem mob_law : ∀ᶠ n : ℕ in atTop, MobLaw n := by
  obtain ⟨C,hC,h⟩ := Mv01Mobius.mobius_totient_zero_bound (1/200) (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ), little_power C (1/40) (by norm_num) 8] with n hn he
  intro p k hp hpn hk
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  by_cases hpk : k/p = 0
  · simp [hpk,T1]
    positivity
  have ha := Nat.mod_lt k (by omega : 0 < p)
  have hdiv : k ≤ 2*p*(k/p) := by
    have := Nat.div_add_mod k p
    have hge : p ≤ p*(k/p) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hpk)
    rw [mul_assoc]
    omega
  have hpw := power_move (n:=n) (p:=p) (k:=k/p) (by omega) hp hpn (Nat.pos_of_ne_zero hpk)
    (hk.trans (Nat.pow_le_pow_left hdiv _))
  have hn0 : 0 < (n:ℝ) := by positivity
  refine (h (p*n) (k/p) (by exact Nat.mul_pos hp (by omega)) (Nat.pos_of_ne_zero hpk)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hpw hC.le).trans ?_
  rw [mul_left_comm,Real.rpow_neg hn0.le,← div_eq_mul_inv,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end MVFour
