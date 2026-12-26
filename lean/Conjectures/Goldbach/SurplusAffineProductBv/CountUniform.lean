import Conjectures.Goldbach.SurplusAffineProductBv.CountPnt
import Conjectures.Goldbach.SurplusAffineProductBv.CountWeight

noncomputable section
open Finset Filter Real
namespace SAPB
open PrimeScale

lemma count_cutoffs {c t : ℝ} (hc : c < 1/2) (ht : 0 < t) (T : ℝ) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ 2 ≤ L N ∧ 2/L N^8 ≤ t ∧
      2*T ≤ (N:ℝ)^(1-c) ∧ (Real.sqrt N + 2) * L N ≤ t * (N:ℝ)^(1-c) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun N : ℕ => (N:ℝ)^(1-c)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-c)).comp tendsto_natCast_atTop_atTop
  have hr := (isLittleO_log_rpow_atTop (by linarith : 0 < 1/2-c)).bound
    (by positivity : 0 < t/3)
  filter_upwards [eventually_ge_atTop 4, hL.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop (2/t)), hY.eventually (eventually_ge_atTop (2*T)),
    tendsto_natCast_atTop_atTop.eventually hr] with N hN hLN htL hTN hrN
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  refine ⟨hN,hLN,?_,hTN,?_⟩
  · have hpow : L N ≤ L N ^ 8 :=
      le_self_pow₀ (by change 1 ≤ Real.log N; linarith) (by decide)
    have hpos : 0 < L N := hL0
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ ht).mp (le_trans htL hpow)
  · simp only [Real.norm_of_nonneg hL0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le (1/2-c))] at hrN
    have hs : 2 ≤ Real.sqrt N := (Real.le_sqrt (by norm_num) hN0.le).mpr (by linarith)
    calc
      _ ≤ 3 * Real.sqrt N * (t/3 * (N:ℝ)^(1/2-c)) :=
        mul_le_mul (by linarith) hrN hL0.le (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow,
          show 3 * ((N:ℝ)^((1:ℝ)/2)) * (t/3 * (N:ℝ)^(1/2-c)) =
            t * ((N:ℝ)^((1:ℝ)/2) * (N:ℝ)^(1/2-c)) by ring,
          ← Real.rpow_add hN0, show (1:ℝ)/2 + (1/2-c) = 1-c by ring]

lemma count_normalize {N p : ℕ} (hN : 4 ≤ N) (hp : 1 ≤ p)
    (hy : 1 < (N:ℝ)/p) :
    (N:ℝ) / p / Real.log ((N:ℝ)/p) * L N / N = h N p / p := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hL0 := Real.log_pos hN1
  have hlog := Real.log_pos hy
  rw [Real.log_div hN0.ne' hp0.ne'] at hlog ⊢
  unfold h L
  rw [show 1 - Real.log p / Real.log N = (Real.log N - Real.log p) / Real.log N by
    rw [sub_div, div_self hL0.ne']]
  field_simp

lemma count_uniform {c t : ℝ} (hc : c < 1/2) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ R N c,
      (1-3*t) * (h N p / p) ≤ ((Z N (bin N p)).card:ℝ) * L N / N ∧
      ((Z N (bin N p)).card:ℝ) * L N / N ≤ (1+t) * (h N p / p) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pi_estimate ht)
  filter_upwards [count_cutoffs hc ht T] with N hs
  obtain ⟨hN,hL,he,hTN,hs⟩ := hs
  intro p hp
  obtain ⟨⟨hp1,_⟩,⟨_,_,hpc⟩,_⟩ := memR hp
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
  have hL0 : 0 < L N := by linarith
  let x := (N:ℝ)/U N (bin N p)
  let y := (N:ℝ)/p
  obtain ⟨hu,hu'⟩ := bin_bounds hL hp1
  have hu0 := hp0.trans_le hu
  have hxy : x ≤ y := div_le_div_of_nonneg_left hN0.le hp0 hu
  have hy : (N:ℝ)^(1-c) ≤ y := by
    unfold y
    rw [le_div_iff₀ hp0]
    refine (mul_le_mul_of_nonneg_left hpc (by positivity : 0 ≤ (N:ℝ)^(1-c))).trans ?_
    rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  have hy0 : 0 < y := div_pos hN0 hp0
  have hx : y / (1+t) ≤ x := by
    unfold y x
    rw [div_div]
    exact div_le_div_of_nonneg_left hN0.le (by positivity)
      (hu'.trans (mul_le_mul_of_nonneg_left (by linarith) hp0.le))
  have hyx : (1-t)*y ≤ x := by
    apply le_trans _ hx
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (sq_nonneg t) hy0.le]
  have hxT : T ≤ x := by
    refine (show T ≤ y/2 by linarith).trans ?_
    exact (div_le_div_of_nonneg_left hy0.le (by positivity) (by linarith : 1+t ≤ 2)).trans hx
  obtain ⟨hx1,hlo,_⟩ := hT x hxT
  obtain ⟨hy1,_,hhi⟩ := hT y (hxT.trans hxy)
  have hsmall : (Real.sqrt N + 2) * Real.log y ≤ t*y := by
    have hyN : y ≤ N := div_le_self hN0.le (by exact_mod_cast hp1)
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hy0 hyN) (by positivity)).trans
      (hs.trans (mul_le_mul_of_nonneg_left hy ht.le))
  obtain ⟨hl,hu''⟩ := q_estimate (by omega : 1 ≤ N) ht ht' hx1 hxy hyx hlo hhi hsmall
  have hlog := Real.log_pos hy1
  rw [← div_le_iff₀ hlog, mul_div_assoc] at hl
  rw [← le_div_iff₀ hlog, mul_div_assoc] at hu''
  rw [← count_normalize hN hp1 hy1]
  constructor
  · rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hL0.le) hN0.le
  · rw [← mul_div_assoc (1+t), ← mul_assoc (1+t)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu'' hL0.le) hN0.le

end SAPB
