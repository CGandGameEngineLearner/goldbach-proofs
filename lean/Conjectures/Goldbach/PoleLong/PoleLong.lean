import Conjectures.Goldbach.PoleLong.PoleBudget

/-! Unconditional cancellation for the same prime powers and the same dyadic
step average as in the TH-8002 criterion, at larger step sizes. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi

def total (S : Finset ℕ) (M H : ℕ) := ∑ d ∈ Ioc H (2*H), mass S M d
def mean (S : Finset ℕ) (M H : ℕ) := total S M H / H

def bandMean (v : ℕ → ℝ) (S : Finset ℕ) (M H : ℕ) :=
  (∑ d ∈ Ioc H (2*H), bandMass v S M d) / H

theorem actual_mean {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (M H : ℕ) :
    mean S M H = bandMean value S M H := by
  unfold mean total bandMean
  congr 1
  refine sum_congr rfl fun d hd => sum_congr rfl fun k hk => ?_
  have hp : 0 < k*d := Nat.mul_pos (mem_Ico.mp hk).1 (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1)
  rw [powerGap_eq hs hp]
  rfl

theorem long_explicit {n M H : ℕ} (hn : 0 < n) {y : ℝ}
    (hy : 2^27 ≤ y) (hz : y^5400 ≤ n) (hl : 512*Real.log n ≤ y)
    (hm : (M:ℝ) ≤ y) (hh : y^2700*(n:ℝ)^(11/2:ℝ) ≤ H)
    {a : Fin 30} (ha : a.val.Coprime 30)
    {v : ℕ → ℝ} (hv : Data v (samples n a))
    (hs : (n:ℝ) ≤ 512*(samples n a).card * Real.log n) :
    bandMean v (samples n a) M H ≤ 1/y := by
  have hy' : 0 < y := by linarith
  have hh' : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hh
  have hN : 0 < (samples n a).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero,zero_mul] at hs
    exact (show 0 < (n:ℝ) by positivity).not_ge hs
  obtain ⟨B,hb,hb',hr⟩ := scale_cap hn hy hz hl ha hv hs
  have h := grid_bound hv hN hb hr (Nat.cast_pos.mp hh')
    (Subset.refl (Ioc H (2*H))) (hits_le M _)
  rw [bandMean,div_le_iff₀ hh',div_mul_eq_mul_div,one_mul]
  exact h.trans (grid_budget hy hm hb hb' hh)

theorem scale_eventually {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2^27 ≤ (n:ℝ)^t ∧ ((n:ℝ)^t)^5400 ≤ n ∧
      512*Real.log n ≤ (n:ℝ)^t ∧ (length n:ℝ) ≤ (n:ℝ)^t := by
  have small := (isLittleO_log_rpow_atTop ht).bound (by norm_num : (0:ℝ) < 1/512)
  have ht₁ := (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  have ht₂ := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht₁.eventually (eventually_ge_atTop (2^27)),
    ht₂.eventually (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually small]
    with n hn hy hl hs
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/512*‖(n:ℝ)^t‖ at hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log n),
    Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hs
  refine ⟨hn,hy,?_,by linarith only [hs],?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_self_of_one_le (by exact_mod_cast hn)
    push_cast
    linarith
  · unfold length deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem data_long {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      ∀ v : ℕ → ℝ, Data v (samples n a) → ∀ M H : ℕ, (M:ℝ) ≤ (n:ℝ)^t → (n:ℝ)^(11/2+2700*t) ≤ H →
        bandMean v (samples n a) M H ≤ 1/(n:ℝ)^t := by
  filter_upwards [scale_eventually ht ht',sample_lower] with n hy hs
  intro a ha v hv M H hm hh
  obtain ⟨hn,h₁,h₂,h₃,_⟩ := hy
  refine long_explicit hn h₁ h₂ h₃ hm ?_ ha hv (hs a ha).2
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity : 0 < (n:ℝ)),
    show t * ↑(2700:ℕ) + 11/2 = 11/2+2700*t by push_cast; ring]
  exact hh

theorem long_mean {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      ∀ M H : ℕ, (M:ℝ) ≤ (n:ℝ)^t → (n:ℝ)^(11/2+2700*t) ≤ H →
        mean (samples n a) M H ≤ 1/(n:ℝ)^t := by
  filter_upwards [data_long ht ht'] with n h
  intro a ha M H hm hh
  rw [actual_mean (sample_proper ha).1]
  exact h a ha value (actual_data ha) M H hm hh

theorem sixth_power :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      mean (samples n a) (length n) (n^6) ≤ 1/(n:ℝ)^(1/5400:ℝ) := by
  have ht : (0:ℝ) < 1/5400 := by norm_num
  filter_upwards [long_mean ht le_rfl,scale_eventually ht le_rfl] with n hf hs
  intro a ha
  exact hf a ha _ _ hs.2.2.2.2 (by norm_num)

theorem long_steps_exist : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    ∃ d ∈ Ioc (n^6) (2*n^6), mass (samples n a) (length n) d < 2 := by
  filter_upwards [sixth_power,scale_eventually (by norm_num : (0:ℝ)<1/5400) le_rfl] with n hf hs
  intro a ha
  have hn := hs.1
  have hr : 1 ≤ (n:ℝ)^(1/5400:ℝ) := by linarith only [hs.2.1]
  have hu := (hf a ha).trans (one_div_le_one_div_of_le (by norm_num) hr)
  rw [mean,div_le_iff₀ (by positivity),div_one,one_mul] at hu
  by_contra! h
  have hi : ∑ _d ∈ Ioc (n^6) (2*n^6), (2:ℝ) ≤ total (samples n a) (length n) (n^6) :=
    sum_le_sum h
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*n^6-n^6 = n^6 by omega] at hi
  linarith only [hi,hu,show 0 < ((n^6:ℕ):ℝ) by positivity]

end HeckeShadow.Pole
