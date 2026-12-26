import Conjectures.Goldbach.SurplusAffineHingeSize.Domain

noncomputable section
open Finset Filter
namespace SASH
namespace Extraction

def Ready (N : ℕ) : Prop :=
  2 ≤ N ∧ 1 ≤ Real.log N ∧ 4*Real.log 2 ≤ Real.log N ∧
    2000*Real.log (Real.log N) ≤ (Real.log N)^(0.02:ℝ)

set_option maxHeartbeats 2500000 in
lemma ready : ∀ᶠ N : ℕ in atTop, Ready N := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).bound
    (by norm_num : (0:ℝ) < 1/2000)
  filter_upwards [eventually_ge_atTop 2,hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (4 * Real.log 2)),hL.eventually ht]
      with N hN h h₂ ht'
  refine ⟨hN,h,h₂,?_⟩
  simp only [Real.norm_of_nonneg (Real.log_nonneg h),Real.norm_of_nonneg
    (Real.rpow_nonneg (Real.log_natCast_nonneg N) (0.02:ℝ))] at ht'
  linarith

set_option maxHeartbeats 2500000 in
lemma log_g {g N : ℕ} (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Real.sqrt N) (hN : 2 ≤ N) :
    Real.log g ≤ Real.log N / 2 := by
  have h := Real.log_le_log (show (0:ℝ) < g by exact_mod_cast hg) hg'
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.sqrt_eq_rpow,Real.log_rpow hN0] at h
  linarith

set_option maxHeartbeats 2500000 in
lemma floor_bound {N g : ℕ} (hN : Ready N) (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Real.sqrt N) :
    Real.log N/4 ≤ Real.log (N/g:ℕ) := by
  have hN2 := hN.1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hgN : g ≤ N := by
    have hs : Real.sqrt N ≤ (N:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast hg'.trans hs
  have hX := Nat.div_pos hgN hg
  have hX0 : (0:ℝ) < (N/g:ℕ) := by exact_mod_cast hX
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  have hdev : N ≤ 2 * (g * (N/g)) := by
    have := Nat.mod_add_div N g
    have := Nat.mod_lt N hg
    have := Nat.le_mul_of_pos_right g hX
    omega
  have hl := Real.log_le_log (by linarith : (0:ℝ)<N)
    (show (N:ℝ) ≤ 2*((g:ℝ)*(N/g:ℕ)) by exact_mod_cast hdev)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hg0.ne' hX0.ne'] at hl
  linarith [log_g hg hg' hN2,hN.2.2.1]

set_option maxHeartbeats 2500000 in
lemma root_bound {N : ℕ} (hN : Ready N) :
    (Real.log N)^(0.02:ℝ) ≤ Real.sqrt (Real.log N) ∧
    (Real.log N)^(0.02:ℝ) ≤ Real.log N := by
  rw [Real.sqrt_eq_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hN.2.1 (by norm_num),
    (Real.rpow_le_rpow_of_exponent_le hN.2.1
      (by norm_num : (0.02:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)⟩

set_option maxHeartbeats 2500000 in
lemma prime_threshold {N g : ℕ} (hN : Ready N) (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Real.sqrt N) :
    (Real.log N)^40 ≤ Real.exp (Real.sqrt (Real.log (N/g:ℕ))) := by
  have hL := zero_lt_one.trans_le hN.2.1
  have hs : Real.sqrt (Real.log N) ≤ 2 * Real.sqrt (Real.log (N/g:ℕ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Real.log_natCast_nonneg _)]
    linarith [floor_bound hN hg hg']
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  push_cast
  linarith [hN.2.2.2,(root_bound hN).1,Real.log_nonneg hN.2.1]

set_option maxHeartbeats 2500000 in
lemma row_log {N g n : ℕ} (hN : Ready N) (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Real.sqrt N)
    (hn : n ∈ rows N g) :
    Real.log N / 4 ≤ Real.log n ∧
    Real.log N - 300*Real.log (Real.log N) ≤ Real.log g + Real.log n ∧
    Real.log g + Real.log n ≤ Real.log N := by
  obtain ⟨hi,hlt,hlo,_⟩ := mem_filter.mp hn
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hN.1)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hi).1
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  have hL := zero_lt_one.trans_le hN.2.1
  have hlow := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul hg0.ne' hn0.ne',Real.log_div hN0.ne' (by positivity),Real.log_pow] at hlow
  push_cast at hlow
  refine ⟨?_,hlow,?_⟩
  · linarith [log_g hg hg' hN.1,hN.2.2.2,(root_bound hN).2,Real.log_nonneg hN.2.1]
  · rw [← Real.log_mul hg0.ne' hn0.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)

end Extraction

theorem floor_large : ∀ᶠ N : ℕ in atTop, ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ Real.sqrt N →
    Real.log N / 4 ≤ Real.log (N/g:ℕ) := by
  filter_upwards [Extraction.ready] with N hN
  exact fun _ hg hg' => Extraction.floor_bound hN hg hg'

end SASH
