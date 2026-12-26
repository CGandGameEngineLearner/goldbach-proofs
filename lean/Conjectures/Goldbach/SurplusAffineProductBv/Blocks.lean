import Conjectures.Goldbach.SurplusAffineMarks
import Conjectures.Goldbach.SurplusAffineProductBv.Packing

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

theorem log_top : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem y_smaller (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, Y N ≤ Real.sqrt N / L N ^ B := by
  filter_upwards [(Real.tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop (max 1 B)),
    log_top.eventually (eventually_gt_atTop 0)] with N h hl
  change max 1 B ≤ Real.log (L N) at h
  obtain ⟨h1,hB⟩ := max_le_iff.mp h
  have hlog : Real.log (L N) * B ≤ 3*(Real.log (L N))^4 := by
    have h2 : (Real.log (L N))^2 ≤ (Real.log (L N))^4 := pow_le_pow_right₀ h1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_left hB (zero_le_one.trans h1)]
  rw [Y, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.rpow_def_of_pos hl, ← Real.exp_neg, Real.exp_le_exp]
  linarith


lemma blocks (hsw : PSW) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∑ d ∈ F N, |hits (pairs N c) (fun x => x ≡ N [MOD d]) -
      hits (pairs N c) (fun x => x.Coprime d) / d.totient| ≤ (N:ℝ) / L N ^ 4 := by
  obtain ⟨S,E,hs⟩ := hsw
  obtain ⟨B,hB,hbv⟩ := TB.theorem_bv 1 0 0 0 2 1 S E (1/3) 15 (by norm_num)
  filter_upwards [y_smaller B, eventually_ge_atTop 64,
    log_top.eventually_ge_atTop 2] with N hy hn hl
  have h3 : 3 ≤ (N:ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hl' : 1 ≤ L N := by linarith
  have hd : (D N).card ≤ 2 := Conjectures.Goldbach.SurplusAffineMarks N N (by omega) le_rfl
  have hb := hbv N h3
  rw [← Real.sqrt_eq_rpow] at hb
  have hb' : TB.BV 1 0 0 0 2 1 S E (1/3) 15 ⌊Y N⌋₊ N := by
    intro α β m hm n hn' ha hb' hα hβ hv hm' hn'' hsw
    exact (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.floor_mono hy)) (fun d _ _ => NNReal.coe_nonneg _)).trans
        (hb α β m hm n hn' ha hb' hα hβ hv hm' hn'' hsw)
  let err := fun (j d : ℕ) => hits (block N c j) (fun x => x ≡ N [MOD d]) -
      hits (block N c j) (fun x => x.Coprime d) / d.totient
  calc
    _ ≤ ∑ d ∈ F N, ∑ j ∈ J N, |err j d| := by
      refine sum_le_sum fun d _ => ?_
      rw [hits_sum,hits_sum,Finset.sum_div,← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ J N, ∑ d ∈ F N, |err j d| := sum_comm
    _ ≤ ∑ _ ∈ J N, (N:ℝ) / L N ^ 15 :=
      sum_le_sum fun _ _ => loss_block hn hl hc.le hd hs hb'
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,J,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
      have hj : (⌈L N ^ 9⌉₊:ℝ) + 1 ≤ L N ^ 11 := by
        have h9 : 2 ≤ L N ^ 9 := hl.trans (le_self_pow₀ hl' (by decide))
        have h10 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L N ^ 9)
        exact le_trans (show (⌈L N ^ 9⌉₊:ℝ) + 1 ≤ L N ^ 10 by
          nlinarith [Nat.ceil_lt_add_one (show 0 ≤ L N ^ 9 by positivity)])
          (pow_le_pow_right₀ hl' (by decide))
      refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
      have hpos : 0 < L N := by linarith
      apply le_of_eq
      field_simp
end SAPB
