import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
namespace NianAffineMove.HS
open Finset Filter
noncomputable section

def PrimeInterval (C : ℝ) : Prop :=
  ∀ (P H : ℝ) (T : Finset ℕ), 0 ≤ P → 2 ≤ H →
    (∀ p ∈ T, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ P+H) →
      (T.card:ℝ) ≤ C * H / Real.log H

def Wide (L s : ℝ) : Prop :=
  2 ≤ L ∧ 0 < s ∧ 1 ≤ L/(4*s) ∧ 7*Real.log L ≤ L/(4*s)

lemma wide_eventually : ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, 0 < s → s^2 ≤ Real.log N →
    Wide (Real.log N) s := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/28)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually h, ht.eventually_ge_atTop 16] with N hN hg
  intro s hs hs'
  set L := Real.log (N:ℝ)
  change 16 ≤ L at hg
  change ‖Real.log L‖ ≤ (1:ℝ)/28 * ‖L^(1/2:ℝ)‖ at hN
  rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hN
  have h0 : 0 ≤ L := by linarith
  have hsq := Real.sq_sqrt h0
  have hl : s ≤ Real.sqrt L := (Real.le_sqrt hs.le h0).mpr hs'
  have hb : 4 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) h0).mpr (by linarith)
  have hsL : Real.sqrt L / 4 ≤ L/(4*s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg L)]
  exact ⟨by linarith,hs,by linarith,by linarith [(le_abs_self _).trans hN]⟩

private lemma box {X Y L : ℝ} (hL : 2 ≤ L) (hX : 0 < X) (hY : 0 < Y)
    (hh : Real.log Y - Real.log X ≤ 1/L^7) : Y ≤ X + (2*X)/L^7 := by
  have hL' : 1 ≤ L := by linarith
  have hL7 : 2 ≤ L^7 := hL.trans (le_self_pow₀ hL' (by decide))
  have ha : 1/L^7 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hL7
  have hb := Real.log_le_sub_one_of_pos (show 0 < X/Y by positivity)
  rw [Real.log_div hX.ne' hY.ne'] at hb
  have hc : (1-1/L^7)*Y ≤ X := (le_div_iff₀ hY).mp (by linarith)
  have hY' : Y ≤ 2*X := by nlinarith [mul_le_mul_of_nonneg_right ha hY.le]
  rw [div_eq_mul_one_div]
  nlinarith [mul_le_mul_of_nonneg_right hY' (show 0 ≤ 1/L^7 by positivity)]

private lemma long {X s L : ℝ} (hX : 0 < X) (hw : Wide L s)
    (h : 1 ≤ 2*s*(Real.log X/L)) :
    2 ≤ 2*X/L^7 ∧ L/(4*s) ≤ Real.log (2*X/L^7) := by
  obtain ⟨hl,hs,hg,hb⟩ := hw
  have hL : 0 < L := by linarith
  have hx : 2*(L/(4*s)) ≤ Real.log X := by
    rw [← mul_div_assoc,le_div_iff₀ hL] at h
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hlog : Real.log (2*X/L^7) = Real.log 2 + Real.log X - 7*Real.log L := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) hX.ne',
      Real.log_pow]
    norm_num
  have hp : Real.log 2 ≤ Real.log (2*X/L^7) := by linarith
  exact ⟨(Real.log_le_log_iff (by norm_num) (by positivity)).mp hp,
    by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]⟩

lemma cluster {C : ℝ} (hC : 0 < C) (hh : PrimeInterval C)
    {N : ℕ} {s : ℝ} (hw : Wide (Real.log N) s) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 1 ≤ 2*s*u N p)
    (hd : ∀ p ∈ T, ∀ q ∈ T, u N q - u N p ≤ 1/(Real.log N)^8) :
    (∑ p ∈ T, oddEuler p / (p:ℝ)) ≤ 16*C*s*(1/(Real.log N)^8) := by
  set L := Real.log (N:ℝ)
  have hL := hw.1
  have hs := hw.2.1
  have hL' : 0 < L := by linarith
  rcases T.eq_empty_or_nonempty with h|hne
  · rw [h,sum_empty]; positivity
  obtain ⟨m,hm,hmin⟩ := exists_min_image T id hne
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (ht m hm).1.pos
  obtain ⟨h₁,h₂⟩ := long hm' hw (ht m hm).2
  have hull (p : ℕ) (hp : p ∈ T) :
      p.Prime ∧ (m:ℝ) ≤ p ∧ (p:ℝ) ≤ m + (2*(m:ℝ))/L^7 := by
    have hp' := (ht p hp).1
    have h : u N p - u N m ≤ 1/L^8 := hd m hm p hp
    unfold u at h
    rw [← sub_div,div_le_iff₀ hL'] at h
    refine ⟨hp',Nat.cast_le.mpr (hmin p hp),box hL hm' (Nat.cast_pos.mpr hp'.pos) (h.trans_eq ?_)⟩
    field_simp
  have htcard := hh _ _ T hm'.le h₁ hull
  have hcard' : (T.card:ℝ) ≤ C*(2*m/L^7)/(L/(4*s)) :=
    htcard.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂)
  calc
    _ ≤ ∑ _p ∈ T, (2:ℝ)/m := by
      refine sum_le_sum fun p hp => ?_
      exact div_le_div₀ (by norm_num) (oddEuler_prime_le (ht p hp).1) hm' (hull p hp).2.1
    _ = (T.card:ℝ)*(2/m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard' (by positivity : (0:ℝ) ≤ 2/m)).trans_eq
      (by field_simp; ring)

end
end NianAffineMove.HS
