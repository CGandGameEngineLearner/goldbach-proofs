import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyDefs

open Finset
open scoped Classical
noncomputable section
namespace SASH.Energy

def invsum (N T : ℕ) := ∑ p ∈ large N T, (1:ℝ) / p
def sqmass : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)^2)
set_option maxHeartbeats 2500000 in
lemma sqmass_nn : 0 ≤ sqmass := tsum_nonneg fun _ => by positivity
lemma sq_bound (N T : ℕ) : (∑ p ∈ large N T, (1:ℝ) / (p:ℝ)^2) ≤ sqmass := by
  have hs : Summable (fun p : ℕ => 1/((p:ℝ)^2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact hs.sum_le_tsum _ (by intros; positivity)

set_option maxHeartbeats 2500000 in
lemma inv_bound (h : CosineBounds) :
    ∃ K : ℝ, 0 < K ∧ ∀ N T : ℕ, 3 ≤ N → 1 ≤ T → invsum N T ≤ Real.log (Q N T) + K := by
  obtain ⟨C,hc,hb⟩ := h.1
  refine ⟨Real.log 3 + C, add_pos (Real.log_pos (by norm_num)) hc, fun N T hN hT => ?_⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hl := logN hN
  have hl' := zero_lt_one.trans_le hl
  have hn' : 2 ≤ N := by omega
  by_cases hle : (T:ℝ) ≤ Real.log N
  · rw [Q,min_eq_left hle]
    have ht : invsum N T ≤ Real.log T + C := hb N T hn' hT
    exact ht.trans (by linarith [Real.log_pos (show (1:ℝ) < 3 by norm_num)])
  rw [Q,min_eq_right (le_of_not_ge hle)]
  let J := ⌈2 * Real.log N⌉₊
  have hj : 2*Real.log N ≤ (J:ℝ) := Nat.le_ceil _
  have hj' : (0:ℝ) < J := by linarith
  have hj1 : 1 ≤ J := Nat.cast_pos.mp hj'
  have hcut : z N J < 2 := by
    apply (Real.log_lt_log_iff (zp N J hN) (by norm_num)).mp
    rw [z,Real.log_rpow hn,div_mul_eq_mul_div,one_mul]
    exact (show Real.log N / J ≤ 1/2 from (div_le_iff₀ hj').mpr (by linarith)).trans_lt
      (by linarith [Real.log_two_gt_d9])
  have hsub : large N T ⊆ large N J := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.floor_lt (zp N J hN).le |>.mpr
      (hcut.trans_le h2),(mem_Ioc.mp hi).2⟩,hp⟩
  have hJ : (J:ℝ) ≤ 3 * Real.log N := by
    have : (J:ℝ) < 2 * Real.log N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hs : invsum N T ≤ invsum N J :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hJ' := Real.log_le_log hj' hJ
  rw [Real.log_mul (by norm_num) hl'.ne'] at hJ'
  exact (hs.trans (hb N J hn' hj1)).trans (by linarith)

set_option maxHeartbeats 2500000 in
theorem large_first (h : CosineBounds) :
    ∃ K : ℝ, 0 < K ∧ ∀ N T : ℕ, 3 ≤ N → 1 ≤ T →
      (∑ p ∈ large N T, v p * u N T p) ≤ 1.44 * Real.log (Q N T) + K := by
  obtain ⟨C,hc,hb⟩ := inv_bound h
  have hsq := sqmass_nn
  refine ⟨2*C + 30*sqmass, by positivity, fun N T hN hT => ?_⟩
  calc
    _ ≤ ∑ p ∈ large N T, ((1.01 * 1.4) * (1/(p:ℝ)) + 28 * (1/(p:ℝ)^2)) := by
      refine sum_le_sum fun p hp => ?_
      rw [u_large hp]
      exact (mul_le_mul_of_nonneg_right (v_fine (prime_large hp)) (by norm_num : (0:ℝ) ≤ 1.4)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have ht := hb N T hN hT
      unfold invsum at ht
      linarith [sq_bound N T,Real.log_nonneg (q_lower hN hT)]

set_option maxHeartbeats 2500000 in
lemma large_subset {N T m : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) (hm : T ≤ m) :
    large N T ⊆ large N m := by
  have hz : z N m ≤ z N T := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.rpow_le_rpow_of_exponent_le hn
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hT) (Nat.cast_le.mpr hm))
  intro p hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_mono hz).trans_lt h1,h2⟩,hpr⟩

set_option maxHeartbeats 2500000 in
theorem large_second (h : CosineBounds) :
    ∃ K : ℝ, 0 < K ∧ ∀ N T m : ℕ, 3 ≤ N → 1 ≤ T → T ≤ m → m < 2*T →
      (∑ p ∈ large N T, v p / u N T p * w N m p) ≤ 1.5 * Real.log T + K := by
  obtain ⟨C,hc,hb⟩ := h.2
  have hsq := sqmass_nn
  refine ⟨C + 60*sqmass + 4, by positivity, fun N T m hN hT hm hm' => ?_⟩
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hm1 : 1 ≤ m := hT.trans hm
  have hs : (∑ p ∈ large N T, w N m p / p) ≤ (2+1/50) * Real.log m + C := by
    apply le_trans _ (show (∑ p ∈ large N m, w N m p / p) ≤ _ from
      hb N m (by omega) hm1)
    exact sum_le_sum_of_subset_of_nonneg (large_subset hN hT hm)
      (fun p _ _ => div_nonneg (w_nn ..) (Nat.cast_nonneg _))
  have hlog := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast hm1)
    (show (m:ℝ) ≤ 2 * T by exact_mod_cast hm'.le)
  rw [Real.log_mul (by norm_num) (by linarith)] at hlog
  calc
    _ ≤ ∑ p ∈ large N T, ((1.01 / 1.4) * (w N m p / p) + (80/1.4) * (1/(p:ℝ)^2)) := by
      refine sum_le_sum fun p hp => ?_
      rw [u_large hp]
      have he := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (v_fine (prime_large hp)) (show (0:ℝ) ≤ 1.4 by norm_num))
        (w_nn N m p)
      have ha := mul_le_mul_of_nonneg_left (w_le N m p)
        (show (0:ℝ) ≤ 20/(p:ℝ)^2 / 1.4 by positivity)
      rw [add_div,add_mul] at he
      exact (he.trans (add_le_add le_rfl ha)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [sq_bound N T,Real.log_nonneg hT',Real.log_two_lt_d9]

end SASH.Energy
