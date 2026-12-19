module

public import EHP.CenteredPolynomialTails

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric

namespace EHP

theorem power_gap_radius_lower (n : ℕ) (hn : 2≤n) (r T : ℝ)
    (hr : 0≤r) (hT : 0≤T) :
    T * |r-T| * r^(n-2) ≤ |r^n-T^n| := by
  have hnr : n=(n-1)+1 := by omega
  have hnr' : n-1=(n-2)+1 := by omega
  have hrn : r^n=r^(n-1)*r := by conv_lhs => rw [hnr,pow_succ]
  have hTn : T^n=T^(n-1)*T := by conv_lhs => rw [hnr,pow_succ]
  have hrn' : r^(n-1)=r^(n-2)*r := by conv_lhs => rw [hnr',pow_succ]
  have hTn' : T^(n-1)=T^(n-2)*T := by conv_lhs => rw [hnr',pow_succ]
  rcases le_total r T with hrt | hTr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr hrt n))]
    have hp := pow_le_pow_left₀ hr hrt (n-2)
    have hp' := pow_le_pow_left₀ hr hrt (n-1)
    calc
      _ = (T-r)*(T*r^(n-2)) := by ring
      _ ≤ (T-r)*(T*T^(n-2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hT) (sub_nonneg.mpr hrt)
      _ = (T-r)*T^(n-1) := by rw [hTn']; ring
      _ ≤ -(r^n-T^n) := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hr]
  · rw [abs_of_nonneg (sub_nonneg.mpr hTr),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT hTr n))]
    have hp' := pow_le_pow_left₀ hT hTr (n-1)
    calc
      _ ≤ r*(r-T)*r^(n-2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTr (sub_nonneg.mpr hTr)) (pow_nonneg hr _)
      _ = (r-T)*r^(n-1) := by rw [hrn']; ring
      _ ≤ r^n-T^n := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hT]

theorem power_cutoff_radius_error (n : ℕ) (hn : 2≤n) (A r T s : ℝ)
    (hr : 0<r) (hT : 0<T)
    (he : |s-r^n|≤A*r^(n-2))
    (hcross : (s≤T^n ∧ T≤r) ∨ (T^n≤s ∧ r≤T)) :
    |r-T|≤A/T := by
  have hpow : |r^n-T^n|≤A*r^(n-2) := by
    rcases hcross with ⟨hs,hTr⟩ | ⟨hs,hrt⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT.le hTr n))]
      have hh := neg_le_abs (s-r^n)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hrt n))]
      have hh := le_abs_self (s-r^n)
      linarith
  have hg := (power_gap_radius_lower n hn r T hr.le hT.le).trans hpow
  have hh : T*|r-T|≤A := (mul_le_mul_iff_left₀ (pow_pos hr _)).mp hg
  exact (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hh)

end EHP
