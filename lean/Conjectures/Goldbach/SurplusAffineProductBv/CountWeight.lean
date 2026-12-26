import Conjectures.Goldbach.SurplusAffineProductBv.PrimeScale
import Conjectures.Goldbach.SurplusAffineProductBv.Defs
import Conjectures.Goldbach.SurplusAffineMarks

noncomputable section
open Finset Filter
namespace SAPB
open PrimeScale

lemma count_weight {c ε : ℝ} (hc : 1/3 < c) (hc' : c < 1/2) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |(∑ p ∈ R N c, h N p / (p:ℝ)) - Real.log (2*c/(1-c))| ≤ ε := by
  let t := (8:ℝ)/ε
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*ε = 8 := div_mul_cancel₀ _ he.ne'
  have hf : Tendsto (fun N : ℕ => (N:ℝ)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hf.eventually (eventually_ge_atTop t),
    prime_sum hc hc'.le (half_pos he)] with N hN hNt hp
  let bad := (M N c).filter (fun p => p ∣ N)
  have hcard : bad.card ≤ 2 := by
    refine (card_le_card ?_).trans
      (Conjectures.Goldbach.SurplusAffineMarks N N (by omega) le_rfl)
    intro p hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    obtain ⟨_,hpp,hc'',_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp,hd,by omega⟩,hc''⟩
  have hbound (p : ℕ) (hm : p ∈ bad) : 0 ≤ h N p / p ∧ h N p / p ≤ 2/t := by
    have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have h₀ := (mem_filter.mp hm).1
    rw [M_eq_band hN (by linarith : c ≤ 1)] at h₀
    obtain ⟨_,hl,hu⟩ := mem_band.mp h₀
    have hpl : t ≤ p := hNt.trans hl.le
    have hp0 := ht.trans_le hpl
    have hh : Real.log p / Real.log N ≤ c := by
      rw [div_le_iff₀ (Real.log_pos hN1), ← Real.log_rpow (by linarith : (0:ℝ) < N)]
      exact Real.log_le_log hp0 hu
    have hd : 0 < 1 - Real.log p / Real.log N := by linarith
    have hu' : h N p ≤ 2 := by rw [h, div_le_iff₀ hd]; linarith
    refine ⟨div_nonneg (by unfold h; positivity) hp0.le, ?_⟩
    exact (div_le_div_of_nonneg_right hu' hp0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) ht hpl)
  have hbad : ∑ p ∈ bad, h N p / p ≤ ε/2 := by
    calc
      _ ≤ ∑ _p ∈ bad, (2:ℝ)/t := sum_le_sum fun p hp => (hbound p hp).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ ht]
        linarith [show (bad.card:ℝ) ≤ 2 by exact_mod_cast hcard]
  have hn : 0 ≤ ∑ p ∈ bad, h N p / p := sum_nonneg fun p hp => (hbound p hp).1
  have hsplit : (∑ p ∈ bad, h N p / p) + (∑ p ∈ R N c, h N p / p) =
      ∑ p ∈ M N c, h N p / p :=
    sum_filter_add_sum_filter_not (M N c) (fun p => p ∣ N) (fun p => h N p / p)
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SAPB
