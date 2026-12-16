module

public import EHP.SmallDegreeShortArcTransfer
public import EHP.SmallDegreeBetaBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section

namespace EHP

private theorem short_interval_powers (x : ℝ) (hlo : 1/7≤x) (hhi : x≤1/6) :
    (3/2:ℝ)^x≤27/25 ∧ (3:ℝ)^x≤121/100 ∧
      (3/2:ℝ)^(4*x)≤33/25 ∧ (3:ℝ)^(-3*x)≤63/100 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3/2) hhi).trans
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hhi).trans
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3/2)
      (show 4*x≤2/3 by linarith)).trans
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
      (show -3*x≤-(3/7) by linarith)).trans
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 7,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]

def movedCoreBound (U t : ℝ) :=
  (t*(100/33)+(t*(100/33))^2)*(U*(27/25)/(5/6))+11*t^2

theorem moved_core_error (x Y U τ t : ℝ) (hx₀ : 1/7≤x) (hx₁ : x≤1/6)
    (hY₀ : 0≤Y) (hY : Y≤U) (hτ : 0≤τ) (htt : τ≤t) (ht : t≤1/100) :
    seriesPerturbationFactor (τ*3)*(Y*(3/2:ℝ)^x/(1-x))+
      (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ movedCoreBound U t := by
  obtain ⟨h15,h3,-,-⟩ := short_interval_powers x hx₀ hx₁
  have ht₀ := hτ.trans htt
  have hU₀ := hY₀.trans hY
  have ht₂ := pow_le_pow_left₀ hτ htt 2
  have hd₂ := pow_le_pow_left₀ hτ (htt.trans ht) 2
  have hrad : 0≤1-(τ*3)^2 := by nlinarith only [hd₂]
  have hd : 99/100≤Real.sqrt (1-(τ*3)^2) := by
    nlinarith only [Real.sq_sqrt hrad,Real.sqrt_nonneg (1-(τ*3)^2),hd₂]
  have he : τ*3/Real.sqrt (1-(τ*3)^2)≤t*(100/33) := by
    apply (div_le_iff₀ (by linarith only [hd])).mpr
    nlinarith only [htt,mul_le_mul_of_nonneg_left hd ht₀]
  have he₂ := add_le_add he (pow_le_pow_left₀ (by positivity) he 2)
  have hM : Y*(3/2:ℝ)^x/(1-x)≤U*(27/25)/(5/6) :=
    div_le_div₀ (by positivity) (mul_le_mul hY h15 (by positivity) (hY₀.trans hY))
      (by norm_num) (by linarith)
  have hterm := mul_le_mul he₂ hM
    (div_nonneg (by positivity) (by linarith)) (by positivity)
  have hbig : (3:ℝ)^(2+x)≤11 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3)]
    norm_num
    linarith
  have hprod := mul_le_mul ht₂ hbig (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) _) (sq_nonneg t)
  have hedge : (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ 11*t^2 := by
    calc
      _ = ((1+x)/(2+x))*(τ^2*(3:ℝ)^(2+x)) := by ring
      _ ≤ 1*(t^2*11) := mul_le_mul ((div_le_one (by linarith)).mpr (by linarith))
        hprod (by positivity) zero_le_one
      _ = _ := by ring
  exact add_le_add hterm hedge

def movedStraightBound (x H t : ℝ) :=
  (4*(H*(121/100)*(1/2)^2/(44/25))+
    2*(2*H^2*(33/25)*(63/100)/(3*x*(1-(1/2:ℝ)^4))))*t/(1/3-t)

theorem moved_straight_error (x E H τ t : ℝ) (hx₀ : 1/7≤x) (hx₁ : x≤1/6)
    (hE₀ : 0≤E) (hH : 0≤H) (hE : E≤H^2) (hτ : 0≤τ) (htt : τ≤t) (ht : t≤1/100) :
    (4*(Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)))+
      2*(2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4))))*τ/(1/3-τ)
      ≤ movedStraightBound x H t := by
  obtain ⟨-,h3,h4,hneg⟩ := short_interval_powers x hx₀ hx₁
  have hroot : Real.sqrt E≤H := by nlinarith only [Real.sq_sqrt hE₀,hE,hH,Real.sqrt_nonneg E]
  have hr : 24/25≤Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(1/2:ℝ)^4),
      Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : 44/25≤(2-x)*Real.sqrt (1-(1/2:ℝ)^4) := by
    have hd := mul_le_mul (show (11/6:ℝ)≤2-x by linarith) hr
      (by norm_num : (0:ℝ)≤24/25) (by linarith : 0≤2-x)
    linarith only [hd]
  have hlin := div_le_div₀ (show 0≤H*(121/100)*(1/2:ℝ)^2 by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul hroot h3 (by positivity) hH)
      (by norm_num : (0:ℝ)≤(1/2:ℝ)^2)) (by norm_num : (0:ℝ)<44/25) hden
  have hnum := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2))
    h4 (by positivity) (by positivity)) hneg (by positivity) (by positivity)
  have xPos : 0<x := by linarith
  have ht₀ := hτ.trans htt
  have hdpos : 0<3*x*(1-(1/2:ℝ)^4) := mul_pos (by positivity) (by norm_num)
  have hquad := div_le_div_of_nonneg_right hnum hdpos.le
  have hb := add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hquad (by norm_num : (0:ℝ)≤2))
  unfold movedStraightBound
  have ha : 0≤2-x := by linarith
  have hb0 : 0≤4*(H*(121/100)*(1/2)^2/(44/25))+
      2*(2*H^2*(33/25)*(63/100)/(3*x*(1-(1/2:ℝ)^4))) := by positivity
  apply div_le_div₀ _ (mul_le_mul hb htt hτ hb0) (by linarith) (by linarith)
  positivity

def movedCurvedBound (N K H T t z : ℝ) :=
  2*(t/2+K*(3/5))*(2*N+2)*z+2*t*(363/100)*(T*H^2+2*H)

theorem moved_bent_error (N K H T τ t z s : ℝ) (hN : 6≤N) (hN₁ : N≤7)
    (hK : 0≤K) (hH : 0≤H) (hT : 0≤T) (hs : 0≤s) (hs₁ : s≤3)
    (hτ : 0≤τ) (htt : τ≤t) (hz : τ^(1-N⁻¹)≤z) :
    2*((1/(2*N))*(N-1)*τ+K*(3/5))*realBetaIntegral (N⁻¹/2) (1/2)*τ^(1-N⁻¹) +
      2*τ*s^(1+N⁻¹)*(T*H^2+2*H) ≤ movedCurvedBound N K H T t z := by
  have hN0 : 0<N := by linarith
  have hx₀ : 1/7≤N⁻¹ := by rw [←one_div N]; exact one_div_le_one_div_of_le hN0 hN₁
  have hx₁ : N⁻¹≤1/6 := by rw [←one_div N]; exact one_div_le_one_div_of_le (by norm_num) hN
  have hb := short_arc_beta_bound (N⁻¹/2) (by positivity)
  rw [show 1/(N⁻¹/2)=2*N by field_simp] at hb
  have hb' : realBetaIntegral (N⁻¹/2) (1/2)≤2*N+2 := by
    linarith only [hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : 1/(2*N)*(N-1)≤1/2 := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hct : 1/(2*N)*(N-1)*τ≤t/2 := by
    linarith only [mul_le_mul hl htt hτ (by norm_num : (0:ℝ)≤1/2)]
  have hf := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hct (le_refl (K*(3/5)))) (by norm_num : (0:ℝ)≤2))
      hb' (realBetaIntegral_pos _ _ (by positivity) (by norm_num)).le
      (by have : 0≤t := hτ.trans htt; positivity))
    hz (Real.rpow_nonneg hτ _) (by have : 0≤t := hτ.trans htt; positivity)
  have h3 := (short_interval_powers _ hx₀ hx₁).2.1
  have hp : s^(1+N⁻¹)≤363/100 := by
    apply (Real.rpow_le_rpow hs hs₁ (by positivity : 0≤1+N⁻¹)).trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]
    linarith only [h3]
  exact add_le_add hf (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left htt (by norm_num : (0:ℝ)≤2)) hp
      (Real.rpow_nonneg hs _) (by have : 0≤t := hτ.trans htt; positivity)) (by positivity))

end EHP
