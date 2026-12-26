import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z02Source
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z06Derivative
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z01Events

section PartReciprocal
/-! Third derivative estimate for the exponential sums occurring in a
Möbius-weighted hyperbola decomposition. -/
noncomputable section
namespace Endpoint

open Finset LegendreFloor.Bilinear
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_neg eK_sub)

def vdcC : ℝ := 12 * higherDerivativeConstant 1

lemma vdcC_ge : 1 ≤ vdcC := by
  unfold vdcC
  linarith [two_le_higherDerivativeConstant 1]

private lemma sixth {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private lemma vdmain {V c B : ℝ}
    (hB : 2 ≤ B) (hV : 0 < V) (hcl : V * B^2400 ≤ c) (hcu : c * B^2400 ≤ V^4) :
    V * (c / V^4) ^ (1 / 6 : ℝ) + V ^ (1 / 2 : ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ)) ≤
      2 * V / B^400 := by
  have hbp : 0 < B := by linarith
  have hcp : 0 < c := lt_of_lt_of_le (by positivity) hcl
  have h1 : (c / V^4) ^ (1 / 6 : ℝ) ≤ 1 / B^400 := by
    apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) (by positivity)
    rw [sixth (by positivity), div_pow, one_pow, ← pow_mul]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcu)
  have h2 : V ^ (1 / 2 : ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ)) ≤ V / B^400 := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) (by positivity)
    rw [div_pow, div_pow, sixth (by positivity), ← pow_mul,
        show (V ^ (1 / 2 : ℝ)) ^ 6 = V ^ 3 by
          rw [← Real.rpow_mul_natCast hV.le]
          norm_num]
    change V ^ 3 / (c / V^4) ≤ V^6 / B^2400
    field_simp
    exact hcl
  calc
    _ ≤ V * (1 / B^400) + V / B^400 := by gcongr
    _ = _ := by ring

private lemma vdint {B V c : ℝ} {p q : ℤ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^2400 ≤ c) (hcu : c * B^2400 ≤ V^4)
    (hpq : p ≤ q) (hp : -(p:ℝ) ≤ V) (hq : V / B^12 ≤ -(q:ℝ)) :
    ‖∑ j ∈ Icc p q, eK (c / (-(j:ℝ)))‖ ≤ vdcC * V / B^348 := by
  have hb : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hc : 0 < c := lt_of_lt_of_le (by positivity) hcl
  have hbv : 2 * B^12 ≤ V := calc
    _ ≤ B * B^12 := by gcongr
    _ = B^13 := by ring
    _ ≤ B^2501 := pow_le_pow_right₀ hb1 (by decide)
    _ ≤ _ := hV
  have hx : 2 ≤ V / B^12 := (le_div_iff₀ (by positivity)).mpr hbv
  have hw : V / B^13 ≤ V / B^12 - 1 := by
    have h : V / B^13 ≤ V / B^12 / 2 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hv.le (by positivity) (by
        rw [pow_succ B 12]; exact mul_le_mul_of_nonneg_left hB (by positivity))
    linarith
  have hsize : ((Icc p q).card : ℝ) ≤ V := by
    have hcard : ((Icc p q).card : ℝ) = (q:ℝ) + 1 - p := by
      exact_mod_cast Int.card_Icc_of_le p q (by omega)
    linarith
  have hband (t : ℝ) (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      V / B^13 ≤ 0 - t ∧ 0 - t ≤ V :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hder (j : ℕ) (_ : j < 1 + 2) (t : ℝ)
      (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      HasDerivAt (inversePhaseDeriv c 0 j) (inversePhaseDeriv c 0 (j+1) t) t :=
    hasDerivAt_inversePhaseDeriv _ _ _ _ (by
      have := (hband t ht).1
      linarith [show 0 < V / B^13 by positivity])
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1)) :
      c / V^4 ≤ inversePhaseDeriv c 0 (1+2) t ∧
        inversePhaseDeriv c 0 (1+2) t ≤ 6 * B^52 * (c / V^4) := by
    obtain ⟨h1,h2⟩ := hband t ht
    have hpos : 0 < 0 - t := lt_of_lt_of_le (by positivity) h1
    change c / V^4 ≤ c * ((3:ℕ).factorial:ℝ) / (0-t)^4 ∧
      c * ((3:ℕ).factorial:ℝ) / (0-t)^4 ≤ _
    rw [show ((3:ℕ).factorial:ℝ) = 6 by norm_num [Nat.factorial]]
    constructor
    · exact (div_le_div_of_nonneg_right (show c ≤ c * 6 by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hpos.le h2 4))
    · calc
        _ ≤ c * 6 / (V / B^13)^4 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) h1 4)
        _ = 6 * B^52 * (c / V^4) := by rw [div_pow, div_div_eq_mul_div]; ring
  have hr := higher_derivative_signed 1 (inversePhaseDeriv c 0) p q hv
    (show 0 < c / V^4 by positivity) (show 1 ≤ 6 * B^52 by
      nlinarith [one_le_pow₀ (n := 52) hb1]) hsize hder hbound
  have hr' : ‖∑ j ∈ Icc p q, eK (c / (-(j:ℝ)))‖ ≤
      higherDerivativeConstant 1 * (6 * B^52) * (V * (c / V^4) ^ (1/6:ℝ) +
        V ^ (1/2:ℝ) * (c / V^4) ^ (-(1 / 6 : ℝ))) := by
    norm_num [inversePhaseDeriv] at hr ⊢
    exact hr
  have hd : 0 ≤ higherDerivativeConstant 1 := by linarith [two_le_higherDerivativeConstant 1]
  exact hr'.trans ((mul_le_mul_of_nonneg_left (vdmain hB hv hcl hcu)
    (by positivity)).trans_eq (by unfold vdcC; field_simp; ring))


lemma vdpos {B V c : ℝ} {s : Finset ℕ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^2400 ≤ c) (hcu : c * B^2400 ≤ V^4)
    (hs : Interval s) (hsb : ∀ v ∈ s, V / B^12 ≤ (v:ℝ) ∧ (v:ℝ) ≤ V) :
    ‖∑ v ∈ s, eK (c / (v:ℝ))‖ ≤ vdcC * V / B^348 := by
  have hbp : 0 < B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hconst : 0 < vdcC := by linarith [vdcC_ge]
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty, norm_zero]; positivity
  let m := s.min' h
  let M := s.max' h
  have hm : m ∈ s := min'_mem _ _
  have hM : M ∈ s := max'_mem _ _
  have hmM : m ≤ M := le_max' _ _ hm
  have he : (∑ v ∈ s, eK (c / (v:ℝ))) =
      ∑ j ∈ Icc (-(M:ℤ)) (-(m:ℤ)), eK (c / (-(j:ℝ))) := by
    apply sum_bij (fun (v : ℕ) _ => -(v:ℤ))
    · intro v hv'
      have ha : m ≤ v := min'_le _ _ hv'
      have hb : v ≤ M := le_max' _ _ hv'
      rw [mem_Icc]; omega
    · intros; omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨(-j).toNat, hs _ hm _ hM _ (by omega) (by omega), by omega⟩
    · intros; simp
  rw [he]
  exact vdint hB hV hcl hcu (by omega) (by simpa using (hsb M hM).2)
    (by simpa using (hsb m hm).1)

lemma reciprocal {B V c : ℝ} {s : Finset ℕ} (hB : 2 ≤ B)
    (hV : B^2501 ≤ V) (hcl : V * B^2400 ≤ |c|) (hcu : |c| ≤ V * B^5018)
    (hs : Interval s) (hsb : ∀ v ∈ s, V / B^12 ≤ (v:ℝ) ∧ (v:ℝ) ≤ V) :
    ‖∑ v ∈ s, eK (c / (v:ℝ))‖ ≤ vdcC * V / B^348 := by
  have hbp : 0 < B := by linarith
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hi : |c| * B^2400 ≤ V^4 := calc
    _ ≤ V * B^5018 * B^2400 := by gcongr
    _ = V * B^7418 := by ring
    _ ≤ V * B^7503 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) hv.le
    _ = V * (B^2501)^3 := by ring
    _ ≤ V * V^3 := by gcongr
    _ = _ := by ring
  have h := vdpos hB hV hcl hi hs hsb
  rcases le_total 0 c with hp|hp
  · simpa [abs_of_nonneg hp] using h
  · rwa [abs_of_nonpos hp, show (fun v : ℕ => eK (-c / (v:ℝ))) =
        (fun v : ℕ => (starRingEnd ℂ) (eK (c / (v:ℝ)))) by
          funext v; rw [neg_div, eK_neg], ← map_sum, Complex.norm_conj] at h

end Endpoint
end
end PartReciprocal

section PartCauchy
noncomputable section
namespace Endpoint
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput

private lemma cross_sum {U V : Finset ℕ}
    {M K : ℝ} {a : ℕ → ℂ} {r : ℕ → ℕ → ℂ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ u ∈ U, ‖a u‖ ≤ M)
    (hr : ∀ u ∈ U, ∀ v ∈ V, ‖r u v‖ ≤ 1)
    (hcross : ∀ u ∈ U, ∀ w ∈ U, u ≠ w →
      ‖∑ v ∈ V, r u v * (starRingEnd ℂ) (r w v)‖ ≤ K) :
    (∑ v ∈ V, ‖∑ u ∈ U, a u * r u v‖^2) ≤
      (U.card:ℝ) * M^2 * ((V.card:ℝ) + U.card*K) := by
  have hh : ∀ u ∈ U, ∀ w ∈ U,
      (∑ v ∈ V, (a u * r u v * (starRingEnd ℂ) (a w * r w v)).re) ≤
      M^2 * ((if u = w then (V.card:ℝ) else 0) + K) := by
    intro u hu w hw
    have hb : ‖∑ v ∈ V, r u v * (starRingEnd ℂ) (r w v)‖ ≤
        (if u = w then (V.card:ℝ) else 0) + K := by
      by_cases he : u = w
      · subst w
        simp only [↓reduceIte]
        apply le_add_of_le_of_nonneg _ hK
        calc
          _ ≤ ∑ v ∈ V, ‖r u v * (starRingEnd ℂ) (r u v)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ V, (1:ℝ) := by
            refine sum_le_sum fun v hv => ?_
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_mul (hr u hu v hv) (hr u hu v hv) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = _ := by simp
      · simpa [he] using hcross u hu w hw he
    have hid : (∑ v ∈ V, a u * r u v * (starRingEnd ℂ) (a w * r w v)) =
        (a u * (starRingEnd ℂ) (a w)) * ∑ v ∈ V, r u v * (starRingEnd ℂ) (r w v) := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by rw [map_mul];ring
    rw [← Complex.re_sum, hid]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (mul_le_mul (ha u hu) (ha w hw) (norm_nonneg _) hM) hb
      (norm_nonneg _) (by positivity)
  simp_rw [complex_sum_norm_sq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ U, M^2 * ((V.card:ℝ) + U.card*K) := by
      refine sum_le_sum fun u hu => ?_
      rw [sum_comm]
      refine (sum_le_sum (hh u hu)).trans_eq ?_
      rw [← mul_sum, sum_add_distrib]
      simp [hu, nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

lemma cauchy_rows {U V : Finset ℕ} {M K : ℝ} {a b : ℕ → ℂ} {r : ℕ → ℕ → ℂ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ u ∈ U, ‖a u‖ ≤ M)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ M)
    (hr : ∀ u ∈ U, ∀ v ∈ V, ‖r u v‖ ≤ 1)
    (hcross : ∀ u ∈ U, ∀ w ∈ U, u ≠ w →
      ‖∑ v ∈ V, r u v * (starRingEnd ℂ) (r w v)‖ ≤ K) :
    ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * r u v‖ ^ 2 ≤
      (V.card:ℝ) * M^2 * ((U.card:ℝ) * M^2 * ((V.card:ℝ) + U.card*K)) := by
  rw [sum_comm]
  have hid (v : ℕ) : (∑ u ∈ U, a u * b v * r u v) = b v * ∑ u ∈ U, a u * r u v := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  simp_rw [hid]
  apply (complex_sum_sq_le V _).trans
  rw [mul_assoc (V.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cross_sum hM hK ha hr hcross) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb v hv) 2) (sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma cauchy_scale {B U V m n C : ℝ} (hB : 2 ≤ B) (hC : 1 ≤ C)
    (hU : B^500 ≤ U) (hUV : U * V = B^5001) (hn0 : 0 ≤ n) (hm0 : 0 ≤ m)
    (hn : n ≤ U * B) (hm : m ≤ V) :
    m * (C*B)^2 * (n * (C*B)^2 * (m + n*(vdcC*V/B^348))) ≤
      (2 * vdcC * C^2 * B^4900)^2 := by
  have hbp : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hv : 0 ≤ V := le_trans hm0 hm
  have hd := vdcC_ge
  have hdp : 0 < vdcC := by linarith
  have hu' : 1 ≤ U * B * vdcC / B^348 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ B^500 * 1 * 1 := by simp [pow_le_pow_right₀ hb1 (show 348 ≤ 500 by decide)]
      _ ≤ _ := by gcongr
  have hsum : m + n * (vdcC*V/B^348) ≤ 2 * (U*B*(vdcC*V/B^348)) := by
    have hm' : m ≤ U * B * (vdcC * V / B^348) := by
      apply hm.trans
      calc
        V = 1 * V := by ring
        _ ≤ (U * B * vdcC / B^348)* V := mul_le_mul_of_nonneg_right hu' hv
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ vdcC*V/B^348 by positivity)]
  calc
    _ ≤ V * (C*B)^2 * (U * B * (C*B)^2 * (2 * (U*B*(vdcC*V/B^348)))) := by gcongr
    _ = 2 * vdcC * C^4 * B^6 * (U*V)^2 / B^348 := by ring
    _ = 2 * vdcC * C^4 * B^9660 := by rw [hUV]; field_simp
    _ ≤ 2 * vdcC * C^4 * B^9800 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hb1 (show 9660 ≤ 9800 by decide)) (by positivity)
    _ ≤ (2 * vdcC * C^2 * B^4900)^2 := by
      have h := mul_le_mul_of_nonneg_right (show 2*vdcC ≤ 4*vdcC^2 by nlinarith)
        (show 0 ≤ C^4 * B^9800 by positivity)
      convert h using 1 <;> ring
end Endpoint
end
end PartCauchy

section PartTypeOne
noncomputable section
namespace Endpoint
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)

variable {B X C : ℝ} {s : Finset ℕ}

def phase (X : ℝ) (n : ℕ) : ℂ := eK (X / (n:ℝ))

lemma unweighted (w : Window B s) (f : Frequency B X) :
    ‖∑ n ∈ s, phase X n‖ ≤ vdcC * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  obtain ⟨hl,hu⟩ := freq_one w f (show (1:ℝ) ≤ 1 from le_rfl) (one_mul (B^5001))
  simp only [div_one] at hl hu
  apply (reciprocal w.two (pow_le_pow_right₀ h1 (show 2501 ≤ 5001 by decide))
    hl hu w.int ?_).trans
  · have hd : 0 < vdcC := by linarith [vdcC_ge]
    rw [div_le_iff₀ (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  · intro v hv
    have hh := scale_range (u:=1) (v:=v) w (U:=1) (by simp) (by simpa using h1)
      zero_lt_one (one_mul (B^5001)) (by simpa using hv)
    exact hh

lemma type_one_row (w : Window B s) (f : Frequency B X) (N u : ℕ)
    (hu : 1 ≤ u) (hu' : (u:ℝ) ≤ B^1000) :
    ‖∑ v ∈ (Icc 1 N).filter (fun v => u*v ∈ s), phase X (u*v)‖ ≤
      vdcC * (B^5001 / u) / B^348 := by
  have hb := w.pos
  have h1 := w.one
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have he : (u:ℝ) * (B^5001 / u) = B^5001 := mul_div_cancel₀ _ hp.ne'
  have hv : B^2501 ≤ B^5001 / u := by
    rw [le_div_iff₀ hp]
    calc
      _ ≤ B^2501 * B^1000 := by gcongr
      _ = B^3501 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hf := freq_one w f (show (1:ℝ) ≤ u by exact_mod_cast hu) he
  have hl : (u:ℝ) ≤ u*B := le_mul_of_one_le_right hp.le h1
  have h := reciprocal w.two hv hf.1 hf.2 (w.slice u N) (fun v h =>
    scale_range w le_rfl hl hp he (mem_filter.mp h).2)
  simp only [phase, Nat.cast_mul, div_div] at h ⊢
  exact h

lemma type_one (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hs : ∀ n, a n ≠ 0 → (n:ℝ) ≤ B^1000) :
    ‖bil ⌊B^5001⌋₊ s a zetaA (phase X)‖ ≤ 5002 * C * vdcC * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  have hd : 0 < vdcC := by linarith [vdcC_ge]
  have hc : 0 < C := by linarith
  let N := ⌊B^5001⌋₊
  have hhm : (∑ u ∈ Icc 1 N, (u:ℝ)⁻¹) ≤ 5002 * B := by
    have h := harmonic_floor_le_one_add_log _ (one_le_pow₀ (n:=5001) h1)
    rw [Real.log_pow] at h
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact h.trans (by push_cast; linarith [Real.log_le_sub_one_of_pos hb])
  let L := C*B * (vdcC * B^5001 / B^348)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  unfold bil
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u ∈ Icc 1 N, L * (u:ℝ)⁻¹ := by
      refine sum_le_sum fun u hu => ?_
      have he : (∑ v ∈ Icc 1 N, if u*v ∈ s then a u * zetaA v * phase X (u*v) else 0) =
          a u * ∑ v ∈ (Icc 1 N).filter (fun v => u*v ∈ s), phase X (u*v) := by
        rw [mul_sum,sum_filter]
        exact sum_congr rfl fun v hv => by rw [zetaA_of_pos (mem_Icc.mp hv).1, mul_one]
      rw [he,norm_mul]
      by_cases hh : a u = 0
      · rw [hh,norm_zero,zero_mul]; positivity
      refine (mul_le_mul (ha u hu) (type_one_row w f N u (mem_Icc.mp hu).1 (hs u hh))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [L]; ring
    _ ≤ L * (5002 * B) := by rw [← mul_sum]; gcongr
    _ = 5002 * C * vdcC * B^4655 := by dsimp [L];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (show 4655 ≤ 4900 by decide)) (by positivity)

end Endpoint
end
end PartTypeOne

section PartSlice
noncomputable section
namespace Endpoint
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_sub eK_norm)

def hit (s : Finset ℕ) (b : Bool) (X : ℝ) (u v : ℕ) : ℂ :=
  if side b u v ∧ u*v ∈ s then phase X (u*v) else 0

def cells (s : Finset ℕ) (b : Bool) (u : ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun v => side b u v ∧ u*v ∈ s

variable {B X U V C : ℝ} {s : Finset ℕ}

lemma hit_norm (s : Finset ℕ) (b : Bool) (X : ℝ) (u v : ℕ) : ‖hit s b X u v‖ ≤ 1 := by
  unfold hit; split <;> simp [phase]

lemma cells_int (w : Window B s) (b : Bool) (u N : ℕ) : Interval (cells s b u N) := by
  intro a ha z hz v hx hy
  simp only [cells, mem_filter, mem_Icc] at ha hz ⊢
  exact ⟨⟨ha.1.1.trans hx,hy.trans hz.1.2⟩, side_mono ha.2.1 hx, w.int _ ha.2.2 _ hz.2.2 _
    (Nat.mul_le_mul_left u hx) (Nat.mul_le_mul_left u hy)⟩

lemma hit_corr (s : Finset ℕ) (b : Bool) (X : ℝ) (u z N : ℕ) :
    (∑ v ∈ Icc 1 N, hit s b X u v * (starRingEnd ℂ) (hit s b X z v)) =
    ∑ v ∈ cells s b u N ∩ cells s b z N, eK ((X/u-X/z)/(v:ℝ)) := by
  have hset : cells s b u N ∩ cells s b z N = (Icc 1 N).filter fun v =>
      (side b u v ∧ u*v ∈ s) ∧ (side b z v ∧ z*v ∈ s) := by
    ext; simp only [cells,mem_inter,mem_filter];tauto
  rw [hset,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  unfold hit
  by_cases hu : side b u v ∧ u*v ∈ s
  · by_cases hz : side b z v ∧ z*v ∈ s
    · simp only [hu,hz, and_self, ↓reduceIte, phase,Nat.cast_mul,sub_div,div_div,eK_sub]
    · simp [hu,hz]
  · simp [hu]

lemma two_slice (w : Window B s) (f : Frequency B X)
    (hC : 1 ≤ C) (a d : ℕ → ℂ) (b : Bool)
    (ha : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖a n‖ ≤ C*B)
    (hd : ∀ n ∈ Icc 1 ⌊B^5001⌋₊, ‖d n‖ ≤ C*B)
    (hU : B^500 ≤ U) (hU' : U ≤ B^2500)
    (t : Finset ℕ) (ht : t ⊆ Icc 1 ⌊B^5001⌋₊)
    (hum : ∀ u ∈ t, U ≤ (u:ℝ) ∧ (u:ℝ) ≤ U*B) :
    ‖∑ u ∈ t, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v‖ ≤
      2 * vdcC * C^2 * B^4900 := by
  have hb := w.pos
  have h1 := w.one
  have hc : 0 < C := by linarith
  have hd0 : 0 < vdcC := by linarith [vdcC_ge]
  have hp : 0 < U := lt_of_lt_of_le (by positivity) hU
  let V := B^5001 / U
  have huv : U * V = B^5001 := mul_div_cancel₀ _ hp.ne'
  clear_value V
  have hV : B^2501 ≤ V := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [huv]
    exact (mul_le_mul_of_nonneg_right hU' (show 0 ≤ B^2501 by positivity)).trans_eq (by ring)
  have hv : 0 < V := pos_of_mul_pos_right (by rw [huv];positivity) hp.le
  have hV' : V ≤ B^5001 := by
    rw [← huv]
    exact le_mul_of_one_le_left hv.le (le_trans (one_le_pow₀ h1) hU)
  have hs : Icc 1 ⌊V⌋₊ ⊆ Icc 1 ⌊B^5001⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hV')
  have hvv : ((Icc 1 ⌊V⌋₊).card:ℝ) ≤ V := by simpa using Nat.floor_le hv.le
  have hut : (t.card:ℝ) ≤ U*B :=
    card_max (by positivity) fun u hu => ⟨(mem_Icc.mp (ht hu)).1, (hum u hu).2⟩
  have hcorr (u : ℕ) (hu : u ∈ t) (z : ℕ) (hz : z ∈ t) (hne : u ≠ z) :
      ‖∑ v ∈ Icc 1 ⌊V⌋₊, hit s b X u v * (starRingEnd ℂ) (hit s b X z v)‖ ≤ vdcC * V / B^348 := by
    rw [hit_corr]
    obtain ⟨hfl,hfu⟩ := freq_diff w f hp hU' huv (hum u hu).1 (hum u hu).2
      (hum z hz).1 (hum z hz).2 hne
    apply reciprocal w.two hV hfl hfu ((cells_int w _ _ _).inter (cells_int w _ _ _))
    exact fun v hv' => scale_range w (hum u hu).1 (hum u hu).2 hp huv
      (mem_filter.mp (mem_inter.mp hv').1).2.2
  have he : (∑ u ∈ t, ∑ v ∈ Icc 1 ⌊B^5001⌋₊, a u * d v * hit s b X u v) =
      (∑ u ∈ t, ∑ v ∈ Icc 1 ⌊V⌋₊, a u * d v * hit s b X u v) := by
    refine sum_congr rfl fun u hu => (sum_subset hs ?_).symm
    intro v hvm hvn
    have hn : u*v ∉ s := fun hy => hvn (mem_Icc.mpr ⟨(mem_Icc.mp hvm).1,
      Nat.le_floor (scale_range w (hum u hu).1 (hum u hu).2 hp huv hy).2⟩)
    simp [hit, hn]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  exact (cauchy_rows (by positivity : 0 ≤ C*B) (by positivity : 0 ≤ vdcC*V/B^348)
    (fun u hu => ha u (ht hu)) (fun v h => hd v (hs h)) (fun u _ v _ => hit_norm s b X u v)
      hcorr).trans (cauchy_scale w.two hC hU huv (Nat.cast_nonneg _) (Nat.cast_nonneg _) hut hvv)

end Endpoint
end
end PartSlice
