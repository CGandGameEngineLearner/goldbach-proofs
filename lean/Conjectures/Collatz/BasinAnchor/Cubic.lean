import Conjectures.Collatz.BasinAnchor.Average
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
noncomputable section
namespace AnchorFusion

lemma log_scale {l : ℕ} (hl : 0 < l) : 1 ≤ 1 + Real.log l := by
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ l from hl)))

lemma choose_prefix {l : ℕ} (hl : 0 < l) :
    ∃ m : ℕ, 0 < m ∧ l ≤ 2^m ∧ (l:ℝ) * Real.sqrt l * rho^m ≤ 1 ∧
      (m:ℝ)+2 ≤ 602 * (1 + Real.log l) := by
  let s := 1 + Real.log l
  have hs : 1 ≤ s := log_scale hl
  let w := ⌈s⌉₊
  have hw : s ≤ w := Nat.le_ceil _
  have hw' : (w:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
  have hwp : 0 < w := Nat.ceil_pos.mpr (by linarith)
  have e : (l:ℝ) ≤ (4:ℝ)^w := by
    calc
      _ = Real.exp (Real.log l) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((w:ℝ)*1) := by
        apply Real.exp_le_exp.mpr
        unfold s at hw
        linarith
      _ = Real.exp 1 ^ w := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  refine ⟨300*w,by omega,?_,?_,?_⟩
  · have u : l ≤ 4^w := by exact_mod_cast e
    apply u.trans
    rw [show (4:ℕ) = 2^2 from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have u : Real.sqrt l ≤ (2:ℝ)^w := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [← pow_mul,mul_comm w,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      exact e
    have eu := mul_le_mul e u (Real.sqrt_nonneg _) (by positivity)
    rw [← mul_pow,show (4:ℝ)*2 = 8 by norm_num] at eu
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left eu (pow_nonneg rho_pos.le _)).trans (contraction w)
  · change _ ≤ 602*s
    push_cast
    linarith

lemma trivial_bound (h l : ℕ) : (badBlock h l : ℝ) ≤ 2^h := by
  classical
  have u (k : ℕ) (p : ℕ → Prop) : count k p ≤ k := by
    unfold count
    exact (card_filter_le _ _).trans (card_range _).le
  have e : badBlock h l ≤ 2^h := u _ _
  exact_mod_cast e

/-- The count of labels is quadratic in the initial segment length in expectation.
One more factor of the initial segment length pays for any selected pair. -/
theorem cubic_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ h l : ℕ, 0 < l →
      (badBlock h l : ℝ) * Real.sqrt h ≤ D * 2^h * (1 + Real.log l)^3 := by
  obtain ⟨C,hC,h⟩ := charge_bound
  refine ⟨(2*C+1)*602^3,by positivity,fun j l hl => ?_⟩
  obtain ⟨m,hm,hlm,hw,hs⟩ := choose_prefix hl
  have scale : ((m:ℝ)+2)^3 ≤ 602^3 * (1 + Real.log l)^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs _
  have upper : ((m:ℝ)+1)*(m+2)+1 ≤ 2*((m:ℝ)+2)^2 := by nlinarith
  have t : 0 ≤ 1 + Real.log l := zero_le_one.trans (log_scale hl)
  apply le_trans (b := (2:ℝ)^j * ((2*C+1)*((m:ℝ)+2)^3))
  · rcases le_or_gt m j with e|e
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
      apply (h m l n hm hlm).trans
      calc
        _ ≤ 2^n * (2^m * (2*((m:ℝ)+2)^2) * (C*((m:ℝ)+2))) := by
          have A := (mean_shapes m l hl hw).trans
            (mul_le_mul_of_nonneg_left upper (by positivity))
          gcongr
          linarith
        _ = 2^(m+n) * ((2*C)*((m:ℝ)+2)^3) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr; linarith
    · have e' : (j:ℝ) < m := by exact_mod_cast e
      have sn : Real.sqrt j ≤ (m:ℝ)+2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity,by nlinarith⟩
      have v : Real.sqrt j ≤ ((m:ℝ)+2)^3 :=
        sn.trans (le_self_pow₀ (by linarith) (by decide))
      exact mul_le_mul (trivial_bound _ _) (v.trans
        (le_mul_of_one_le_left (by positivity) (by linarith))) (by positivity) (by positivity)
  · calc
      _ ≤ 2^j * ((2*C+1)*(602^3*(1+Real.log l)^3)) := by gcongr
      _ = _ := by ring

theorem block_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ h l : ℕ, 0 < h → 0 < l →
      (badBlock h l : ℝ) * Real.sqrt h ≤ D * 2^h * (1 + Real.log l)^4 := by
  obtain ⟨D,hD,h⟩ := cubic_bound
  exact ⟨D,hD,fun j l _ hl => (h j l hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (log_scale hl) (by decide)) (by positivity))⟩

end AnchorFusion
end
