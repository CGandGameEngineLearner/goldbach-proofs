import Conjectures.Goldbach.SurplusAffineHingeMove.HMidLaw
import Mathlib.Analysis.SpecialFunctions.Exp

namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical

namespace HS

private lemma bandError {N : ℕ} (hL : 1 ≤ Real.log N) :
    (∑ s ∈ bands N, (s:ℝ)^4 * (1 / (Real.log N)^6)) ≤ 1 / Real.log N := by
  set L := Real.log (N:ℝ)
  have hL0 := zero_lt_one.trans_le hL
  have hc : ((bands N).card:ℝ) ≤ L := by
    have h : (bands N).card = ⌊Real.sqrt L⌋₊ := by simp [bands,L]
    rw [h]
    exact (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hL))
  calc
    _ ≤ ∑ _s ∈ bands N, (1:ℝ)/L^2 := by
      refine sum_le_sum fun s hs => ?_
      have hs' : s ≤ ⌊Real.sqrt L⌋₊ := (mem_Icc.mp hs).2
      have hsl := (Nat.cast_le.mpr hs' : (s:ℝ) ≤ ⌊Real.sqrt L⌋₊).trans
        ((Nat.floor_le (Real.sqrt_nonneg L)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hL)))
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsl 4)
        (by positivity : 0 ≤ 1/L^6)).trans_eq (by field_simp)
    _ = ((bands N).card:ℝ)*(1/L^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/L^2)).trans_eq (by field_simp)

private lemma bandSum {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (t : ℝ), 1 ≤ Real.log N → 0 ≤ t →
      (∑ s ∈ bands N, (s:ℝ)^4 * (Real.exp (1-δ*s/2) * t + 1/(Real.log N)^6)) ≤
        B * (t + 1/Real.log N) := by
  let f := fun s : ℕ => (s:ℝ)^4 * Real.exp (-(δ/2)*s)
  have hf : Summable f := Real.summable_pow_mul_exp_neg_nat_mul 4 (by positivity)
  have hf0 (s : ℕ) : 0 ≤ f s := by unfold f; positivity
  let B := (∑' s : ℕ, f s)*Real.exp 1
  have hb : 0 ≤ B := mul_nonneg (tsum_nonneg hf0) (Real.exp_pos _).le
  refine ⟨B+1,by positivity,?_⟩
  intro N t hL ht
  have hl := zero_lt_one.trans_le hL
  have hmain (s : ℕ) : (s:ℝ)^4 * (Real.exp (1-δ*s/2)*t) = f s*(Real.exp 1*t) := by
    unfold f
    rw [show (1-δ*(s:ℝ)/2)= -(δ/2)*s+1 by ring, Real.exp_add]
    ring
  simp_rw [mul_add,hmain]
  rw [sum_add_distrib,← sum_mul]
  have hm : (∑ s ∈ bands N, f s)*(Real.exp 1*t) ≤ B*t := by
    rw [show B*t = (∑' s : ℕ, f s) * (Real.exp 1*t) by unfold B; ring]
    exact mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun s _ => hf0 s)) (by positivity)
  exact (add_le_add hm (bandError hL)).trans
    (by nlinarith only [ht,mul_nonneg hb (show 0 ≤ 1/Real.log N by positivity)])

end HS

theorem pairBound (inv : InvInput) (mid : MidLaw) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (b : Bool) (h a : ℝ),
      |h| ≤ 1 → |a| ≤ 1 → pairBundle N δ b h a ≤ C * (gain b h + 1/Real.log N) := by
  obtain ⟨B,hB,hb⟩ := HS.bandSum hd
  obtain ⟨C,hC,hmid⟩ := mid
  obtain ⟨D,hD,hrough⟩ := harmonic_rough inv
  refine ⟨C*D*B,by positivity,?_⟩
  have hv := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hmid,hv,eventually_ge_atTop 2] with N hm hL hn
  intro b h a hh ha
  change 1 ≤ Real.log N at hL
  have hg : 0 ≤ gain b h := by unfold gain; split <;> positivity
  have hL0 := zero_lt_one.trans_le hL
  rw [mul_assoc (C*D)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb N _ hL hg) (by positivity : 0 ≤ C*D))
  unfold pairBundle
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hs' := (mem_Icc.mp hs).1
  have hrate := hrough N s (roughAt N s) hn hs' (fun v hv' =>
    ⟨(mem_Icc.mp (mem_filter.mp hv').1).1,(mem_Icc.mp (mem_filter.mp hv').1).2,
      (mem_filter.mp hv').2⟩)
  let E := Real.exp (1-δ*s/2) * gain b h + 1/(Real.log N)^6
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ (s:ℝ)^2 * ∑ v ∈ roughAt N s, oddEuler v/(v:ℝ) * (C*s*E) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv' => ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (hm δ s v b h a hd hs hv' hh ha)
        (div_nonneg (oddEuler_pos v).le (Nat.cast_nonneg v))
    _ = (s:ℝ)^2 * ((∑ v ∈ roughAt N s, oddEuler v/(v:ℝ)) * (C*s*E)) := by rw [sum_mul]
    _ ≤ (s:ℝ)^2 * (D*s * (C*s*E)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrate (by positivity)) (sq_nonneg _)
    _ = _ := by unfold E; ring

end
end NianAffineMove
