import Conjectures.Goldbach.RhSchoenfeldPsi

noncomputable section
open Real Chebyshev
namespace ResearchPiLarge

lemma log_le_sqrt' {a : ℝ} (ha : 0 < a) : log a ≤ √a := by
  have hs := Real.sqrt_pos.2 ha
  have h := Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos 1))
  rw [Real.log_div hs.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt ha.le] at h
  have he := Real.exp_one_gt_d9
  have : 2 * √a / exp 1 ≤ √a := by
    rw [div_le_iff₀ (exp_pos _)]
    nlinarith
  rw [mul_div_assoc] at this
  linarith

lemma prime_power_gap {x : ℝ} (hx : 10^10 ≤ x) :
    ψ x - θ x ≤ 1.9 * √x := by
  have hx0 : 0 < x := by linarith
  let a := x ^ ((1:ℝ) / 6)
  have ha : 0 < a := Real.rpow_pos_of_pos hx0 _
  have hx6 : a ^ 6 = x := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hs : √x = a ^ 3 := by
    rw [← hx6, show a ^ 6 = (a ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : x ^ (2 : ℝ)⁻¹ = a ^ 3 := by rwa [Real.sqrt_eq_rpow, one_div] at hs
  have h3 : x ^ (3 : ℝ)⁻¹ = a ^ 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h40 : 40 ≤ a := by
    by_contra! ht
    have := pow_lt_pow_left₀ ht ha.le (by norm_num : 6 ≠ 0)
    norm_num at this
    linarith
  have hl4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hcomp := psi_sub_theta_le_psi_add_psi_add_psi x
  have h5 : ψ (x ^ (5:ℝ)⁻¹) ≤ ψ (x ^ (3:ℝ)⁻¹) :=
    psi_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  rw [h2,h3] at hcomp
  rw [h3] at h5
  have hl3 : log (a^3) ≤ 3 * √a := by
    rw [Real.log_pow]
    norm_num
    linarith [log_le_sqrt' ha]
  have hsq : √(a ^ 3) * √a = a ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), show a^3*a = (a^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have hsm : ψ (a ^ 2) ≤ 5.4 * a^2 := by
    exact (psi_le_const_mul_self (sq_nonneg a)).trans (by gcongr; linarith)
  have hbig : ψ (a ^ 3) ≤ 1.4 * a^3 + 6 * a^2 := by
    have hone : 1 ≤ a^3 := one_le_pow₀ (by linarith)
    apply (psi_le hone).trans
    calc _ ≤ 1.4 * a^3 + 2 * √(a^3) * (3 * √a) := by gcongr
         _ = _ := by linear_combination 6 * hsq
  have hdom := mul_le_mul_of_nonneg_right h40 (sq_nonneg a)
  rw [hs]
  rw [show a * a^2 = a^3 by ring] at hdom
  linarith only [hcomp,h5,hsm,hbig,hdom, sq_nonneg a]

end ResearchPiLarge


end

noncomputable section
open Real
namespace ResearchPiLarge

lemma scaled_log_lower : 2.21 ≤ log (3*π) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<9.3/8 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h
  norm_num at h
  obtain hpi := Real.pi_gt_d4
  have hh := Real.log_le_log (show (0:ℝ)<9.3 by norm_num) (show 9.3 ≤ 3*π by linarith)
  linarith [Real.log_two_gt_d9]

lemma log_above_bound {y : ℝ} (hy : 100000 ≤ y) : 11.4 ≤ log y := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<100000/(2^16) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num at h
  have hlo := Real.log_le_log (show (0:ℝ)<100000 by norm_num) hy
  linarith [Real.log_two_gt_d9]

lemma smoothing_scalar {y B : ℝ} (hy : 100000 ≤ y) (hB : 50 ≤ B) (hB' : B ≤ y/3)
    (hlog : log (B/π) ≤ √(B/π)) :
    let Z := (log (B/π))^2/(2*π) + 9/20
    3.001*y + (y+3)*Z + 4 + 1.9*y ≤ y*((2*log y)^2 - 2*(2*log y))/(8*π) := by
  intro Z
  have hpi := Real.pi_pos
  have hpiL := Real.pi_gt_d4
  have hpiU := Real.pi_lt_d4
  have hy0 : 0 ≤ y := by linarith
  have hBp : 0 < B/π := div_pos (by linarith) hpi
  have hlogB : 0 ≤ log (B/π) := Real.log_nonneg ((le_div_iff₀ hpi).2 (by linarith))
  have hlog2 := pow_le_pow_left₀ hlogB hlog 2
  rw [Real.sq_sqrt hBp.le] at hlog2
  have hzSmall : 3*Z+4 ≤ 0.06*y := by
    have hz1 : Z ≤ B/(2*π^2) + 9/20 := by
      change _ + 9/20 ≤ _ + 9/20
      apply add_le_add _ le_rfl
      calc (log (B/π))^2/(2*π) ≤ (B/π)/(2*π) := div_le_div_of_nonneg_right hlog2 (by positivity)
           _ = _ := by ring
    have hd : (18:ℝ) ≤ 2*π^2 := by nlinarith
    have hz2 : B/(2*π^2) ≤ (y/3)/18 :=
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) hd).trans
        (div_le_div_of_nonneg_right hB' (by norm_num))
    linarith only [hz1,hz2,hy]
  have hlogY := log_above_bound hy
  have hlogBY : log (B/π) ≤ log y - 2.21 := by
    have hbcomp : B/π ≤ y/(3*π) := by
      rw [div_le_div_iff₀ hpi (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hB' hpi.le]
    have hh := Real.log_le_log hBp hbcomp
    rw [Real.log_div (show y ≠ 0 by linarith) (show 3*π ≠ 0 by positivity)] at hh
    linarith [scaled_log_lower]
  have hzMain := pow_le_pow_left₀ hlogB hlogBY 2
  have hz : Z ≤ (log y-2.21)^2/(2*π)+9/20 := by
    exact add_le_add (div_le_div_of_nonneg_right hzMain (show (0:ℝ) ≤ 2*π by positivity)) le_rfl
  have hcoef : 3.001 + ((log y-2.21)^2/(2*π)+9/20) + 0.06 + 1.9 ≤
      ((2*log y)^2-2*(2*log y))/(8*π) := by
    field_simp
    nlinarith only [hpiU,hlogY]
  calc 3.001*y+(y+3)*Z+4+1.9*y = y*(3.001+Z+1.9)+(3*Z+4) := by ring
       _ ≤ y*(3.001+((log y-2.21)^2/(2*π)+9/20)+1.9)+0.06*y := by gcongr
       _ = y*(3.001+((log y-2.21)^2/(2*π)+9/20)+0.06+1.9) := by ring
       _ ≤ y*(((2*log y)^2-2*(2*log y))/(8*π)) := mul_le_mul_of_nonneg_left hcoef hy0
       _ = _ := by ring

end ResearchPiLarge


end

noncomputable section
open Chebyshev Real
namespace ResearchPiLarge

theorem smooth_with_third (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^10 ≤ x) :
    let y := √x
    let B : ℝ := ⌊y/3⌋₊
    let Z := (log (B/π))^2 /(2*π) + 9/20
    |ψ x - x| ≤ 3.001*y + (y+3)*Z + 4 := by
  let y := √x
  let m := ⌊y/3⌋₊
  let B : ℝ := m
  let Z := (log (B/π))^2 /(2*π) + 9/20
  change |ψ x-x| ≤ 3.001*y+(y+3)*Z+4
  have hy : 100000 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2=x := Real.sq_sqrt (by linarith)
  have hb1 : B ≤ y/3 := Nat.floor_le (by linarith)
  have hb2 : y/3 < B+1 := Nat.lt_floor_add_one _
  have hb : 50 ≤ B := by linarith
  have hB : 0 < B := by linarith
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let n := ⌊x⌋₊
  have hn1 : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn2 : x < n+1 := Nat.lt_floor_add_one _
  have hn : 2 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hsn : √(n:ℝ) ≤ y := Real.sqrt_le_sqrt hn1
  have hN (d : ℝ) (hd : B-1/2 ≤ d) : (n:ℝ)/d ≤ 3.001*y := by
    rw [div_le_iff₀ (by linarith : 0 < d)]
    have e : y/3-1.5 ≤ d := by linarith
    have h := mul_le_mul_of_nonneg_left e hy0
    have h1 : 13504.5 ≤ y := by linarith
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 h1)]
  let W := SchoenfeldRH.zeroSumW B
  have hw : 0 ≤ W := SchoenfeldRH.zeroSumW_nonneg _
  have hBW : B*W ≤ Z := SchoenfeldRH.zeroSumW_le_of_RH' hRH B hb
  have hU := SchoenfeldRH.psi_sub_le_of_RH hRH n hn (B+1/2) (by linarith)
  have hne (k : ℕ) : B-1/2 ≠ 2*(k:ℝ) := by
    intro h
    have he : (2:ℝ)*m = 4*(k:ℝ)+1 := by change (2:ℝ)*B = _; linarith
    have hnat : 2*m = 4*k+1 := by exact_mod_cast he
    omega
  have hL := SchoenfeldRH.sub_psi_le_of_RH hRH n hn (B-1/2) (by linarith) hne
  rw [show B+1/2-1/2=B by ring] at hU
  rw [show B-1/2+1/2=B by ring] at hL
  change ψ (n:ℝ)-n ≤ _ + √(n:ℝ)*((B+1/2)*W)+3 at hU
  change (n:ℝ)-ψ (n:ℝ) ≤ _ + (√(n:ℝ)+1)*((B-1/2)*W)+3 at hL
  have hupper : √(n:ℝ)*((B+1/2)*W) ≤ (y+3)*Z := by
    calc _ ≤ y*((B+1/2)*W) := by gcongr
         _ = (y*(B+1/2))*W := by ring
         _ ≤ ((y+3)*B)*W := mul_le_mul_of_nonneg_right (by nlinarith) hw
         _ = (y+3)*(B*W) := by ring
         _ ≤ _ := by gcongr
  have hprod : 0 ≤ (B-1/2)*W := mul_nonneg (by linarith) hw
  have hlower : (√(n:ℝ)+1)*((B-1/2)*W) ≤ (y+3)*Z := by
    calc _ ≤ (y+3)*(B*W) := by gcongr <;> linarith
         _ ≤ _ := by gcongr
  rw [psi_eq_psi_coe_floor, abs_le]
  change _ ≤ ψ (n:ℝ) - x ∧ ψ (n:ℝ)-x ≤ _
  constructor <;> linarith [hN (B+1/2-1) (by linarith), hN (B-1/2+1) (by linarith)]

end ResearchPiLarge



end

namespace ResearchPiLarge
open Chebyshev Real
theorem highThetaOfRH (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^10 ≤ x) :
    |θ x-x| ≤ √x*((log x)^2-2*log x)/(8*π) := by
  let y := √x
  let B : ℝ := ⌊y/3⌋₊
  let Z := (log (B/π))^2/(2*π)+9/20
  have hy : 100000 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hb' : y/3 < B+1 := Nat.lt_floor_add_one _
  have hb1 : 50 ≤ B := by linarith
  have hb2 : B ≤ y/3 := Nat.floor_le (by linarith)
  have hsm : |ψ x-x| ≤ 3.001*y+(y+3)*Z+4 := smooth_with_third hRH hx
  have hg := prime_power_gap hx
  have hval := smoothing_scalar hy hb1 hb2 (log_le_sqrt' (div_pos (by linarith) Real.pi_pos))
  have hlog : 2*log y = log x := by
    dsimp [y]; rw [Real.log_sqrt (by linarith)]; ring
  change 3.001*y+(y+3)*Z+4+1.9*y ≤ y*((2*log y)^2-2*(2*log y))/(8*π) at hval
  rw [hlog] at hval
  have he : θ x-x = (ψ x-x) - (ψ x-θ x) := by ring
  rw [he]
  have htri := abs_sub (ψ x-x) (ψ x-θ x)
  rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))] at htri
  change ψ x-θ x ≤ 1.9*y at hg
  exact htri.trans ((add_le_add hsm hg).trans hval)
end ResearchPiLarge

section
open Complex Real
-- Functional-equation bridge from the desk module RhSchoenfeldPsi, adapted from
-- RHPrimeError/Converse.lean at c55887da. Original module notices:
-- Copyright 2026 Andrew V. Sutherland; copyright (c) 2024 James Sundstrom,
-- (c) 2025 Stefan Kebekus and (c) 2026 Matteo Cipollina. Apache License 2.0.
-- The scaled smoothing estimates and prime-power conversion above are new.
private theorem schoenfeldRH_of_halfPlane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg re h0
    rw [neg_re, natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hwn
  have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring
end

theorem Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11
    (hgrh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ x : ℝ, 10^10 ≤ x → |Chebyshev.theta x-x| ≤
      Real.sqrt x *((Real.log x)^2-2*Real.log x)/(8*Real.pi) := by
  have hRH := schoenfeldRH_of_halfPlane (fun s hs hne => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hgrh 1 1 s hs (Or.inr hne))
  exact fun x hx => ResearchPiLarge.highThetaOfRH hRH hx
