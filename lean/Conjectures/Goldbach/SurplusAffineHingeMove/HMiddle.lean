import Conjectures.Goldbach.SurplusAffineHingeMove.HMiddleBase
namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical
open Middle

theorem middle (inv : InvInput) (sin : SinInput) (sm : SampleLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (δ : ℝ) (s v : ℕ) (b : Bool) (h a : ℝ), 0 < δ → s ∈ bands N → v ∈ roughAt N s →
      |h| ≤ 1 → |a| ≤ 1 →
      (∑ w ∈ smoothAt N s δ, oddEuler w/(w:ℝ) *
        ∑ p ∈ primesAt N s, oddEuler p/(p:ℝ) * pairCharge N v w p b h a) ≤
      C*s*(Real.exp (1-δ*s/2) * gain b h + 1/(Real.log N)^6) := by
  obtain ⟨A,hA,hint⟩ := integrated inv sin
  obtain ⟨B,hB,herr⟩ := harmonic_fixed inv 2 (by decide)
  obtain ⟨C,hC,hsamp⟩ := sm
  refine ⟨2*C*(A+B),by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hint,hsamp,eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with N hm hp hn hL
  change 1 ≤ Real.log N at hL
  have hl := zero_lt_one.trans_le hL
  intro δ s v b h a _hd hs _hv hh ha
  obtain ⟨hs1,hsy⟩ := mem_Icc.mp hs
  have hs2 : (s:ℝ)^2 ≤ Real.log N := by
    have hle : (s:ℝ) ≤ Real.sqrt (Real.log N) :=
      (Nat.cast_le.mpr hsy).trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact (Real.le_sqrt (Nat.cast_nonneg _) hl.le).mp hle
  let S := smoothAt N s δ
  let z := Real.exp (1-δ*s/2)
  have hz : 0 < z := Real.exp_pos _
  have hg := Peel.gain_nn b h
  have hw (w : ℕ) (h : w ∈ S) : 1 ≤ w ∧ w ≤ N ∧ smooth N s w := by
    obtain ⟨hi,hs,_⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hs⟩
  have hmean (y : ℝ) (hy : |y|≤1) :
      (∑ w ∈ S, oddEuler w/(w:ℝ) * I N w b y) ≤ z * (A * gain b y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm s S b y hs1 hs2 hy hw) hz.le)
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tilted hs1 hw) (I_nn _ _ _ _)
  have h₁ := hmean h hh
  have h₂ := hmean (-h) (by rwa [abs_neg])
  have hgain : gain b (-h) = gain b h := by simp [gain]
  rw [hgain] at h₂
  have h₃ : (∑ w ∈ S, oddEuler w/(w:ℝ) * (2*((2:ℝ)^w.primeFactors.card / (Real.log N)^8))) ≤
      2*B*(1/(Real.log N)^6) := by
    have ht := herr N hn hL S (fun w h => ⟨(hw w h).1,(hw w h).2.1⟩)
    norm_num only [Nat.cast_ofNat] at ht
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 2 / (Real.log N)^8 by positivity)) (le_of_eq (by field_simp)))
    rw [mul_sum]
    exact sum_le_sum fun w _ => le_of_eq (by ring)
  calc
    _ ≤ ∑ w ∈ S, oddEuler w/(w:ℝ) * (C*s*(I N w b h + I N w b (-h) +
          2*((2:ℝ)^w.primeFactors.card / (Real.log N)^8))) := by
      refine sum_le_sum fun w h => mul_le_mul_of_nonneg_left ?_ (amp_nn _)
      exact sample_pair hp hl hs1 hs2 (hw w h).1 (hw w h).2.1 v b hh ha
    _ = C*s*((∑ w ∈ S, oddEuler w/(w:ℝ) * I N w b h) +
          (∑ w ∈ S, oddEuler w/(w:ℝ) * I N w b (-h)) +
          ∑ w ∈ S, oddEuler w/(w:ℝ) * (2*((2:ℝ)^w.primeFactors.card / (Real.log N)^8))) := by
      rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun w _ => by ring
    _ ≤ C*s*(z*(A*gain b h)+z*(A*gain b h)+2*B*(1/(Real.log N)^6)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by positivity)
    _ ≤ _ := by
      change _ ≤ 2*C*(A+B)*s*(z * gain b h + 1/(Real.log N)^6)
      linarith only [show 0 ≤ C*s*B*z*gain b h by positivity,
        show 0 ≤ C*s*A*(1/(Real.log N)^6) by positivity]
end
end NianAffineMove
