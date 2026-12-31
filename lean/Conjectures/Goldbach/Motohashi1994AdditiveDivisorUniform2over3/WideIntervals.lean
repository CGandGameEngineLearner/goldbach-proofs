import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.KloostermanZeta
-- SPDX-License-Identifier: Apache-2.0

/-! Control the separated and stationary contributions on wide
intervals, then divide the spectral estimate by frequency. -/

/-! ## Weak Zero -/

section
/-!
Uniform estimate for the weak modes with transverse frequency zero.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 030–033
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff ComplexConjugate

theorem zero_mass {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ), p ≠ 0 → ∀ (N : ℕ), 1 ≤ N →
      ∑ a ∈ Finset.Icc 1 N, ‖klDensity p 0 a‖ ≤ C*(p.natAbs:ℝ)^(ν/2:ℝ)*(N:ℝ)^ν := by
  obtain ⟨C,hC,H⟩ := weight_sum (by positivity : (0:ℝ) < ν/2)
  refine ⟨C,hC,?_⟩
  intro p hp N _
  have h1 := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hp)
  have eq : (Finset.Icc 1 N) = (Finset.range N).image (fun j : ℕ => j+1) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    exact ⟨fun h => ⟨x-1,by omega,by omega⟩,by rintro ⟨j,h,rfl⟩;omega⟩
  rw [eq,Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (H h1 (Finset.range N)) (by positivity : 0 ≤ (N:ℝ)^ν))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  let a := j+1
  have ha : 0 < (a:ℝ) := by unfold a; positivity
  have hab : (a:ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have hm := norm_kloostermanSum_zero_left_le (j+1) p
  rw [poisson_kl_signed, Nat.gcd_comm] at hm
  have he := congrArg norm (positive_density_formula (j+1) p 0)
  simp only [RCLike.norm_conj,norm_mul,norm_inv,Complex.norm_natCast] at he
  rw [he,mul_comm]
  have hw := weight_nonneg p.natAbs a
  calc
    _ ≤ weight p.natAbs a*(a:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = weight p.natAbs a * (a:ℝ)^(-1-2*(ν/2:ℝ)) * (a:ℝ)^ν := by
      rw [mul_assoc,← Real.rpow_add ha,show (-1-2*(ν/2:ℝ)+ν) = -1 by ring,Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab hν.le) (by positivity)

set_option maxHeartbeats 1300000 in
theorem weak_integrated_zero {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i N : ℕ) (k : ℤ) (M R : ℝ),
      0 < g → 1 ≤ N → 0 < M → 0 < R → k*((h/g:ℕ):ℤ) ≠ 0 →
      ‖frequencyBlock W h g i N M R k 0‖ ≤ C*((k*((h/g:ℕ):ℤ)).natAbs:ℝ)^(ν/2:ℝ)*(N:ℝ)^ν*R*cutoffVariation W M := by
  obtain ⟨D,hD,T⟩ := radial_weight_budget
  obtain ⟨C,hC,H⟩ := zero_mass hν
  refine ⟨4*D*C,by positivity,?_⟩
  intro W hW h g i N k M R hg hN hm hR hkp
  let p := k*((h/g:ℕ):ℤ)
  let V (x:ℝ) := ‖deriv W x‖+‖W x‖/x
  let B := 4*D*C*(p.natAbs:ℝ)^(ν/2:ℝ)*(N:ℝ)^ν*R
  let S := Finset.Icc 1 N
  let F (x:ℝ) := ∑ a ∈ S, (radialWeight i a:ℂ)*modeAt W h g a k 0 R x
  have hval (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) : ‖F x‖ ≤ B*V x := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hV : 0 ≤ V x := by dsimp only [V]; positivity
    have each (a : ℕ) (ha : a ∈ S) :
        ‖(radialWeight i a:ℂ)*modeAt W h g a k 0 R x‖ ≤ ‖klDensity p 0 a‖*(D*V x*(4*R)) := by
      have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
      let : NeZero a := ⟨ha0.ne'⟩
      let J (r:ℝ) := (radialWeight i a:ℂ)*radialBoundary W h g a R x r*eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(0:ℝ)*r/a)
      have e : (radialWeight i a:ℂ)*modeAt W h g a k 0 R x = conj (klDensity p 0 a)*∫r in R/2..4*R,J r := by
        simp only [modeAt,dite_eq_right ha0.ne',dualMode,Int.cast_zero,← positive_density_formula]
        rw [← mul_assoc,mul_comm (radialWeight i a:ℂ),mul_assoc,← intervalIntegral.integral_const_mul]
        apply congrArg (fun z : ℂ => conj (klDensity p 0 a)*z)
        apply intervalIntegral.integral_congr;intro r _; dsimp only [J];ring
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (f:=J) (C:=D*V x)
        (by intro r hr; rw [uIoc_of_le (by linarith)] at hr
            simpa only [J,Int.cast_zero] using T W (hW.of_le (by norm_num)) h g a i k 0 R x r hg ha0 hx0 (by linarith [hr.1]))
      rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at hb
      rw [e,norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD hV))) (norm_nonneg _)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum each).trans
    rw [← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (H p hkp N hN) (by positivity : 0 ≤ D*V x*(4*R))).trans_eq
    dsimp only [B];ring
  have hab : M/2 ≤ 4*M := by linarith
  have hiV : IntervalIntegrable V volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)))).intervalIntegrable_of_Icc hab
  have hF : IntervalIntegrable F volume (M/2) (4*M) := by
    have hs := IntervalIntegrable.sum S (fun a ha =>
      (modeAt_integrable W hW h g a hg (Finset.mem_Icc.mp ha).1 hm hR k 0).const_mul (radialWeight i a:ℂ))
    have equ : F = ∑ a ∈ S, (fun x => (radialWeight i a:ℂ)*modeAt W h g a k 0 R x) := by
      funext x; simp only [F,Finset.sum_apply]
    rw [equ]; exact hs
  change ‖∫ x in (M/2)..(4*M), F x‖ ≤ B*∫ x in (M/2)..(4*M),V x
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (intervalIntegral.integral_mono_on hab
    hF.norm (hiV.const_mul B) hval)

set_option maxHeartbeats 1300000 in
theorem weak_zero_portion {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/300) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℕ, 1 ≤ h → ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (M Δ η : ℝ), 1 ≤ M → (h:ℝ) ≤ M →
      ‖modePortion W h M Δ η (smallZeroMode M (M^ν))‖ ≤ D*h.divisors.card*(h:ℝ)^(1/4+ν)*M^(1/2+17*ν)*cutoffVariation W M := by
  classical
  obtain ⟨C,hC,H⟩ := weak_integrated_zero hν
  obtain ⟨G,hG,HG⟩ := radial_grid_log_budget hν
  refine ⟨4*225*G*(801*400*C),by positivity,?_⟩
  intro h hh
  let b := 801*400*C*(h:ℝ)^(1/4+ν)
  intro W hW M Δ η hM hhm
  let T := M^ν
  have hT : 1 ≤ T := Real.one_le_rpow hM hν.le
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hm := zero_lt_one.trans_le hM
  let V := cutoffVariation W M
  have hV : 0 ≤ V := cutoffVariation_nonneg W hm.le
  let K (g : ℕ) (s : ℕ × ℕ) := smallZeroFrequencies (gridCutoff M Δ η g s) M T g s
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ K g s, (2*(Real.pi:ℂ)*I*k)⁻¹*
        frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0‖ ≤
        225*G*b*M^(1/2+17*ν)*V := by
    let N := weilDivisorLimit M h g
    have hg0 := Nat.pos_of_mem_divisors hg
    have hb : 0 ≤ b := by dsimp only [b];positivity
    have hsq : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hhm hg0).1
    by_cases hn : 1 ≤ N
    · have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
      have hN : (N:ℝ) ≤ 20*M := by nlinarith [sq_nonneg ((N:ℝ)-1)]
      let E := b*225*M^(1/2+17*ν)*V/T^2
      have hE : 0 ≤ E := by dsimp only [E]; positivity
      have col (s : ℕ × ℕ) (hs : s ∈ radialGrid N) :
          ‖∑ k ∈ K g s, (2*(Real.pi:ℂ)*I*k)⁻¹*frequencyBlock W h g s.1 N M (2^s.2) k 0‖ ≤ E := by
        let R := (2:ℝ)^s.2
        have axes := grid_area hM hhm hg0 hn hs
        let P := 200*2*T
        have hp : 0 ≤ P := by dsimp [P];positivity
        have hf (k : ℤ) (hk : k ∈ K g s) : |(k:ℝ)| ≤ P :=
          (frequency_bounds hm (by positivity) (by positivity) hg0 ht.le
            (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1 axes.1 axes.2 (Finset.mem_filter.mp hk).2).1
        have hcard := frequency_set_count (K g s) hp hf
        have hcard' : ((K g s).card:ℝ) ≤ 801*T := hcard.trans (by dsimp only [P];linarith only [hT])
        let D := C*(P*(h:ℝ)^(1/4+ν))*(N:ℝ)^ν*R*V
        have hD : 0 ≤ D := by dsimp only [D,R];positivity
        have each (k : ℤ) (hk : k ∈ K g s) :
            ‖(2*(Real.pi:ℂ)*I*k)⁻¹*frequencyBlock W h g s.1 N M R k 0‖ ≤ D := by
          have kn := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
          have hgd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg0
          have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero kn (by exact_mod_cast (show h/g ≠ 0 by omega))
          have hh' := H W hW h g s.1 N k M R hg0 hn hm (by dsimp only [R];positivity) kp
          have ab (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
            cases n with
            | ofNat t => simp [abs_of_nonneg]
            | negSucc t =>
              simp only [Int.natAbs_negSucc,Nat.cast_succ,Int.cast_negSucc]
              rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) t; linarith)];ring
          simp only [Int.natAbs_mul,Nat.cast_mul,Int.natAbs_natCast,ab] at hh'
          rw [norm_mul]
          apply (mul_le_of_le_one_left (norm_nonneg _) (freq_coefficient_norm (Finset.mem_filter.mp hk).1)).trans
          apply hh'.trans
          have h1 : 1 ≤ P := by unfold P;linarith
          have h2 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
          have t : (|(k:ℝ)| * ((h/g:ℕ):ℝ))^(ν/2:ℝ) ≤ P*(h:ℝ)^(1/4+ν) := by
            have b : ((h/g:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.div_le_self h g
            have u := mul_le_mul (hf k hk) b (Nat.cast_nonneg _) hp
            apply (Real.rpow_le_rpow (by positivity) u (by positivity : (0:ℝ) ≤ ν/2)).trans
            rw [Real.mul_rpow hp (Nat.cast_nonneg _)]
            exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le h1
              (by linarith : (ν/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
              (Real.rpow_le_rpow_of_exponent_le h2 (by linarith)) (by positivity) hp
          dsimp only [D]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t hC) (by positivity))
            (by dsimp [R]; positivity)) hV
        apply (norm_sum_le ..).trans
        apply (Finset.sum_le_sum each).trans
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply (mul_le_mul_of_nonneg_right hcard' hD).trans
        have he := weak_exponent hM hν hν' (R:=R) (X:=(N:ℝ)) (T:=T) (by dsimp [R]; positivity) (by positivity)
          (actual_box_scales hM hhm hg0 hs).2.1 (by linarith) rfl
        have hpow : (N:ℝ)^ν ≤ (N:ℝ)^(ν:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hsmall := (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by dsimp [R];positivity : 0 ≤ R))
          (pow_le_pow_right₀ hT (by decide : 4 ≤ 16)) (by positivity) (by dsimp [R];positivity)).trans he
        apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
        calc _ = (b*V)*(R*(N:ℝ)^ν*T^4) := by dsimp only [D,b,P];ring
             _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (mul_nonneg hb hV)).trans_eq (by ring)
      apply (norm_sum_le ..).trans
      apply (Finset.sum_le_sum col).trans
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (HG N M hM hN) hE).trans_eq (by dsimp only [E];field_simp [ht.ne']; ring)
    · have z : N = 0 := by omega
      have he (s : ℕ × ℕ) (k : ℤ) : frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0 = 0 := by
        change frequencyBlock W h g s.1 N M (2^s.2) k 0 = 0; simp [frequencyBlock,z]
      simp only [he,mul_zero,Finset.sum_const_zero,norm_zero];positivity
  rw [small_zero_eq,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul];dsimp only [V,b];ring

end UniformDivisor.Spectral
end
end

/-! ## Wide Long -/

section
/-!
Truncation of the first Poisson sum with the normalized second divisor
weight. Seven powers control the larger modulus range.

Adapted from DeshouillersIwaniec1982AdditiveDivisor2over3 parts 011 and 013
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 800000 in
theorem balanced_truncation (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h g a r : ℕ) {M Δ B H : ℝ}, 0 < Δ → Δ ≤ M →
      0 < g → 0 < a → 0 < r → 0 ≤ B → 0 < H → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
      (∀ x ∉ Icc (M/2) (4*M), W x = 0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      let q : ℝ := weilAPModulus g a r
      let T := q/(2*Real.pi*Δ)
      let K := (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ)
      let F := weilAPFourierTerm h g a r M 0 W
      ‖(q:ℂ)⁻¹*(∑' k : ℤ, if k=0 then 0 else F k) - ∑ k ∈ K, (q:ℂ)⁻¹*F k‖
      ≤ ((4*M-M/2)*(C*B)/q)*T^2*(T/H)^N*reciprocalSquareMass := by
  obtain ⟨C,hC,Hc⟩ := balanced_product_budget (N+2)
  refine ⟨C,hC,?_⟩
  intro h g a r M Δ B H hΔ hΔM hg ha hr hB hH W hW hs hL hR hJet
  have hM := hΔ.trans_le hΔM
  let p := balancedParameter h g a r M
  have hp : p ∈ coreParameterBox := balancedParameter_mem hM h g a r
  let G (x : ℝ) := W x*balancedProfile p (x/M)
  have hmap : ContDiff ℝ ∞ (fun x : ℝ => (p,x/M)) := contDiff_const.prodMk (contDiff_id.div_const _)
  have hG : ContDiff ℝ ∞ G := hW.mul (balancedProfile_smooth.comp (f:=fun x : ℝ => (p,x/M)) hmap)
  have he : G = weilAPKernel W 0 h g a r := by
    funext x
    simp only [G,weilAPKernel,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    by_cases hx : x ∈ Icc (M/2) (4*M)
    · exact congrArg (fun z : ℂ => W x*z) (balanced_identity hM (Nat.cast_pos.mpr hr) h g a hg ha hx).symm
    · simp [hs x hx]
  have zeroJet (x : ℝ) (hv : W =ᶠ[𝓝 x] 0) (j : ℕ) : iteratedDeriv j G x = 0 := by
    have hz : G =ᶠ[𝓝 x] 0 := by
      filter_upwards [hv] with y hy
      change W y*balancedProfile p (y/M) = 0
      rw [show W y = 0 from hy,zero_mul]
    simpa using hz.iteratedDeriv_eq j
  have qpos : 0 < weilAPModulus g a r := by unfold weilAPModulus; positivity
  apply progression_truncation h g a r hM hΔ (mul_nonneg hC.le hB) hH qpos 0 W N
    (fun j => iteratedDeriv j G) (by simpa only [iteratedDeriv_zero] using he)
  · intro j _ x _
    rw [iteratedDeriv_succ]
    exact (hG.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt
  · intro j _
    exact (hG.continuous_iteratedDeriv j (by exact_mod_cast le_top)).continuousOn
  · exact fun j _ => ⟨zeroJet _ hL j,zeroJet _ hR j⟩
  · intro x hx
    apply (le_div_iff₀ (pow_pos hΔ _)).mpr
    rw [mul_comm]
    exact Hc hΔ hΔM hB p hp W hW hJet x hx

theorem wide_tail_order {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ {M T H : ℝ}, 1 ≤ M → 0 ≤ T → 0 < H → T*M^η ≤ H →
    (T/H)^N ≤ (M^7)⁻¹ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (7/η)
  refine ⟨N,?_⟩
  intro M T H hM hT hH hcut
  have hM0 : 0 < M := one_pos.trans_le hM
  have hP := Real.rpow_pos_of_pos hM0 η
  have hr : T/H ≤ (M^η)⁻¹ := by
    rw [inv_eq_one_div,div_le_div_iff₀ hH hP]
    linarith
  have hN' : (7:ℝ) ≤ η*N := by have hh := (div_lt_iff₀ he).mp hN; linarith
  have hN'' := Real.rpow_le_rpow_of_exponent_le hM hN'
  have hw : M^7 ≤ (M^η)^N := by
    rw [Real.rpow_mul hM0.le,Real.rpow_natCast] at hN''
    simpa only [Real.rpow_ofNat] using hN''
  exact (pow_le_pow_left₀ (div_nonneg hT hH.le) hr _).trans (by rw [inv_pow]; exact inv_anti₀ (by positivity) hw)

theorem wide_progression_cost {M Δ q B H Z : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hq : 1 ≤ q)
    (hq' : q ≤ 20*M^2) (hB : 0 ≤ B) (hH : 0 < H) (hZ : 0 ≤ Z) (N : ℕ)
    (hpow : ((q/(2*Real.pi*Δ))/H)^N ≤ (M^7)⁻¹) :
    let T := q/(2*Real.pi*Δ)
    ((4*M-M/2)*B/q)*T^2*(T/H)^N*Z ≤ (1600*B*Z)/M^2 := by
  let T := q/(2*Real.pi*Δ)
  have hM0 := one_pos.trans_le hM
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have ht : T ≤ 20*M^2 := by
    have hπ : 1 ≤ 2*Real.pi*Δ := by
      calc 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ _ := le_mul_of_one_le_right (by positivity) hΔ
    exact (div_le_self (show 0 ≤ q by linarith) hπ).trans hq'
  have hA : (4*M-M/2)*B/q ≤ 4*M*B :=
    (div_le_self (mul_nonneg (by linarith) hB) hq).trans (by gcongr; linarith)
  dsimp only
  calc _ ≤ ((4*M*B)*(20*M^2)^2*(M^7)⁻¹)*Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hA (pow_le_pow_left₀ hT ht 2) (sq_nonneg _) (by positivity))
          hpow (pow_nonneg (div_nonneg hT hH.le) _) (by positivity)) hZ
       _ = _ := by field_simp [hM0.ne']; ring

set_option maxHeartbeats 800000 in
theorem wide_pair_sum_bound (h : ℕ) (M : ℝ) (hM : 1 ≤ M) (hh : (h:ℝ) ≤ M^2)
    (F : ℕ → ℕ → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ g ∈ h.divisors, ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∀ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), ‖F g a r‖ ≤ B) :
    ‖4 * ∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
       ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), F g a r‖
      ≤ 4*h.divisors.card*(20*M^2)*B := by
  have hgBound (g : ℕ) (hg : g ∈ h.divisors) :
      let I := Finset.Icc 1 (weilDivisorLimit M h g)
      ‖∑ a ∈ I, ∑ r ∈ I.filter (fun r => r.Coprime a), F g a r‖ ≤ 20*M^2*B := by
    let L := weilDivisorLimit M h g
    let I := Finset.Icc 1 L
    have cardI : I.card = L := by simp [I,Nat.card_Icc]
    have inner (a : ℕ) (ha : a ∈ I) :
        ‖∑ r ∈ I.filter (fun r => r.Coprime a), F g a r‖ ≤ (L:ℝ)*B := by
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun r hr => hb g hg a ha r hr)).trans ?_)
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hcard : (I.filter (fun r => r.Coprime a)).card ≤ L := cardI ▸ Finset.card_filter_le ..
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum inner).trans ?_)
    change (∑ _a ∈ I, (L:ℝ)*B) ≤ 20*M^2*B
    simp only [Finset.sum_const,nsmul_eq_mul,cardI]
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (wide_divisor_range hM (le_self_pow₀ hM (by decide)) hh (Nat.pos_of_mem_divisors hg)).2.1 hB
  rw [norm_mul]
  have hc : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [hc]
  calc _ ≤ 4*(∑ _g ∈ h.divisors, 20*M^2*B) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum hgBound)) (by norm_num)
       _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

open private DiAdditiveResearch.Arithmetic.commute_box from Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part013 in
set_option maxHeartbeats 800000 in
theorem wide_smooth_boxes {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : ℕ) {M Δ B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^2 → 0 ≤ B →
      ∀ W : ℝ → ℂ, ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖doublePoissonNonzeroSum h M 0 W - smoothBoxSum h M Δ η W‖ ≤ D*h.divisors.card*B := by
  obtain ⟨N,hN⟩ := wide_tail_order hη
  obtain ⟨C,hC,hcut⟩ := balanced_truncation N
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨N,128000*C*reciprocalSquareMass,by positivity,?_⟩
  intro h M Δ B hΔ hΔM hh hB W hW hs hL hR hJ
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  have hΔ0 := one_pos.trans_le hΔ
  let F (g a r : ℕ) := (((weilAPModulus g a r:ℝ):ℂ)⁻¹) *
    ∑' k : ℤ, if k=0 then 0 else weilAPFourierTerm h g a r M 0 W k
  let Q (g : ℕ) (s : ℕ × ℕ) (a r : ℕ) := finiteBoxMode h g a r M W (gridCutoff M Δ η g s)
  let T (g a r : ℕ) := F g a r -
    ∑ s ∈ radialGrid (weilDivisorLimit M h g), (gridWeight s a r:ℂ)*Q g s a r
  have hb : ∀ g ∈ h.divisors, ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∀ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      ‖T g a r‖ ≤ 1600*(C*B)*reciprocalSquareMass/M^2 := by
    intro g hg a ha r hr
    obtain ⟨ha0,ha'⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hr0,hr'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    have hg0 := Nat.pos_of_mem_divisors hg
    apply grid_average_error ha0 ha' hr0 hr' (F g a r) (fun s => Q g s a r) _
    intro s _ hw
    obtain ⟨hpos,hhcut⟩ := gridCutoff_valid hM0 hΔ0 g a r s hw
    have hq : 0 < weilAPModulus g a r := by unfold weilAPModulus; positivity
    have ht := hcut h g a r hΔ0 hΔM hg0 ha0 hr0 hB hpos W hW hs hL hR hJ
    have hcost := wide_progression_cost hM hΔ (by exact_mod_cast hq : (1:ℝ) ≤ weilAPModulus g a r)
      ((wide_divisor_range hM (le_self_pow₀ hM (by decide)) hh hg0).2.2 a ha' r hr') (mul_nonneg hC.le hB) hpos hZ N
      (hN hM (by positivity) hpos hhcut)
    simpa only [F,Q,finiteBoxMode,Finset.mul_sum] using ht.trans hcost
  have ht := wide_pair_sum_bound h M hM hh T _ (by positivity) hb
  have he : doublePoissonNonzeroSum h M 0 W - smoothBoxSum h M Δ η W =
      4*∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
        ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), T g a r := by
    unfold doublePoissonNonzeroSum weilPrimitiveSum smoothBoxSum
    simp only [T,F,Q,Finset.sum_sub_distrib,mul_sub,Complex.ofReal_inv]
    congr 2
    apply Finset.sum_congr rfl
    intro g _
    exact (DiAdditiveResearch.Arithmetic.commute_box _ _ _ (fun s a r => (gridWeight s a r:ℂ)*finiteBoxMode h g a r M W (gridCutoff M Δ η g s))).symm
  rw [he]
  refine ht.trans_eq ?_
  field_simp [hM0.ne']
  ring

end UniformDivisor.Spectral
end
end

/-! ## Wide Transverse -/

section
/-!
Bounds for the sizes of the dual boxes and the second truncation.

Adapted from DeshouillersIwaniec1982AdditiveDivisor2over3 parts 027 to 029
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped Topology ContDiff ComplexConjugate


theorem wide_grid_cutoff {M Δ η : ℝ} (hm : 1 ≤ M) (hΔ : 1 ≤ Δ) (he : η ≤ 1) {h g i j : ℕ}
    (hh : (h:ℝ) ≤ M^2) (hg : g ∈ h.divisors) (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g)) :
    gridCutoff M Δ η g (i,j) ≤ 7056*M^4 := by
  have hp := (Real.rpow_le_rpow_of_exponent_le hm he).trans_eq (Real.rpow_one _)
  have hden : 1 ≤ 2*Real.pi*Δ := by
    have ht : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact ht.trans (le_mul_of_one_le_right (by positivity) hΔ)
  have area := (wide_axes hm (le_self_pow₀ hm (by decide)) hh hg hs).2.2
  apply max_le (by linarith [one_le_pow₀ (n:=4) hm]) _
  calc _ ≤ ((g:ℝ)*(2*2^i)*(2*2^j))*M :=
          mul_le_mul (div_le_self (by positivity) hden) hp (by positivity) (by positivity)
       _ = 4*(g*2^i*2^j)*M := by ring
       _ ≤ 4*(200*M^2)*M := by gcongr
       _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hm (by decide : 3 ≤ 4),pow_nonneg (zero_le_one.trans hm) 3]

theorem wide_dual_counts {M Δ η : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hη : η ≤ 1)
    {h g : ℕ} (hh : (h:ℝ) ≤ M^2) (hg : 0 < g) (hg' : g ∈ h.divisors) :
    let L := weilDivisorLimit M h g
    (L:ℝ) ≤ 20*M ∧ ((radialGrid L).card:ℝ) ≤ 484*M^2 ∧
      ∀ s ∈ radialGrid L, ((boxFrequencies (gridCutoff M Δ η g s)).card:ℝ) ≤ 15000*M^4 := by
  let L := weilDivisorLimit M h g
  have hL : (L:ℝ) ≤ 20*M := (wide_limit hM hh hg).trans (by linarith)
  refine ⟨hL,?_,?_⟩
  · simp only [radialGrid,Finset.card_product,radialScales,Finset.card_range]
    push_cast
    have hj : (Nat.log 2 L:ℝ) ≤ L := by exact_mod_cast Nat.log_le_self 2 L
    have hlog : (Nat.log 2 L:ℝ)+2 ≤ 22*M := by linarith
    calc _ ≤ (22*M)*(22*M) := mul_le_mul hlog hlog (by positivity) (by positivity)
         _ = _ := by ring
  · intro s hs
    have hM4 : 1 ≤ M^4 := one_le_pow₀ hM
    have Hle := wide_grid_cutoff hM hΔ hη hh hg' hs
    exact (frequency_count (H:=gridCutoff M Δ η g s) (le_max_left ..)).trans (by linarith)

set_option maxHeartbeats 800000 in
theorem wide_transverse_cutoff {η : ℝ} (hη : 0 < η) (P : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ) (_hW : ContDiff ℝ 1 W) (h g a : ℕ) (k : ℤ) (i j : ℕ)
      {M Δ x B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^2 → 0 < g → 0 < a → a ≤ weilDivisorLimit M h g →
      j ∈ radialScales (weilDivisorLimit M h g) → radialWeight i a ≠ 0 → x ∈ Icc (M/2) (4*M) →
      ‖W x‖ ≤ B → Δ*‖deriv W x‖ ≤ B →
      let R := (2:ℝ)^j; let K := transverseCutoff M η R g i k
      ‖radialDual W h g a k R x - finiteRadialDual W h g a k R x K‖ ≤ D*B/(M^P) := by
  obtain ⟨n,hn⟩ := choose_tail_order hη
  let N := n*(P+3)
  obtain ⟨C,hC,H⟩ := radialDual_truncation N
  obtain ⟨E,hE,HE⟩ := longitudinal_size_uniform
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨42*400*E*C*reciprocalSquareMass,by positivity,?_⟩
  intro W hW h g a k i j M Δ x B hΔ hΔM hh hg ha haL hj hwi hx hs hd
  let R := (2:ℝ)^j
  let T := (a:ℝ)/(2*Real.pi*R)
  let K := transverseCutoff M η R g i k
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  have hΔ0 := one_pos.trans_le hΔ
  have hB := (norm_nonneg _).trans hs
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hx0 : 0 < x := by linarith [hx.1]
  have hcut : 16*|(k:ℝ)*x|/((g:ℝ)*R^2) ≤ K := by
    apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
    rw [abs_mul,abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (k:ℝ))]
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTH : T*M^η ≤ K := by
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (radialWeight_upper hwi) (by positivity)) (Real.rpow_nonneg hM0.le _)
  have hb := H W h g a k R x K hg ha hR hK hcut
  let L := weilDivisorLimit M h g
  have hL : (L:ℝ) ≤ 20*M := (wide_limit hM hh hg).trans (by linarith)
  have hR' : R ≤ 42*M := by have he := (box_scale_size hj).2; push_cast at he; dsimp [R]; linarith
  have hT : T ≤ 20*M := by
    have hπ : 1 ≤ 2*Real.pi*R := by
      calc 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ _ := le_mul_of_one_le_right (by positivity) (box_scale_size hj).1
    exact (div_le_self (Nat.cast_nonneg _) hπ).trans ((by exact_mod_cast haL : (a:ℝ) ≤ L).trans hL)
  have hsize := (HE W hW h g a hg ha hΔ0 hΔM hx.1 hs hd).trans (div_le_self (mul_nonneg hE.le hB) hΔ)
  have hn' := hn hM hT0 hK hTH
  have hsmall : (T/K)^N ≤ (M^(P+3))⁻¹ := by
    dsimp only [N]
    rw [pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hn' (P+3)).trans
    rw [inv_pow]
    have hfour : M ≤ M^4 := by simpa only [pow_one] using (pow_le_pow_right₀ hM (by decide : 1 ≤ 4))
    exact inv_anti₀ (pow_pos hM0 (P+3)) (pow_le_pow_left₀ hM0.le hfour (P+3))
  refine hb.trans ?_
  change longitudinalSize W h g a x*(R*C)*T^2*(T/K)^N*reciprocalSquareMass ≤ _
  calc _ ≤ (E*B)*(42*M*C)*(20*M)^2*(M^(P+3))⁻¹*reciprocalSquareMass := by gcongr
       _ = _ := by rw [pow_add]; field_simp; ring

open private DiAdditiveResearch.Arithmetic.sum_cap from Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part029 in
set_option maxHeartbeats 800000 in
theorem wide_weighted_bound (h : ℕ) {M Δ η E : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hη : η ≤ 1)
    (hh : (h:ℝ) ≤ M^2) (hE : 0 ≤ E) (F : ℕ → ℕ × ℕ → ℕ → ℤ → ℂ)
    (hF : ∀ g ∈ h.divisors, ∀ s ∈ radialGrid (weilDivisorLimit M h g), ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      radialWeight s.1 a ≠ 0 → ∀ k ∈ boxFrequencies (gridCutoff M Δ η g s), ‖F g s a k‖ ≤ E) :
    ‖weightedBoxSum h M Δ η F‖ ≤ 580800000*h.divisors.card*M^7*E := by
  have hM0 := one_pos.trans_le hM
  let T (g : ℕ) (s : ℕ × ℕ) (a : ℕ) := ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
    (2*(Real.pi:ℂ)*Complex.I*k)⁻¹*F g s a k
  let U (g : ℕ) (s : ℕ × ℕ) := ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g), (radialWeight s.1 a:ℂ)*T g s a
  let V (g : ℕ) := ∑ s ∈ radialGrid (weilDivisorLimit M h g), U g s
  have hV (g : ℕ) (hg : g ∈ h.divisors) : ‖V g‖ ≤ 484*M^2*(20*M*(15000*M^4*E)) := by
    have hg0 := Nat.pos_of_mem_divisors hg
    obtain ⟨hL,hG,hK⟩ := wide_dual_counts hM hΔ hη hh hg0 hg
    apply DiAdditiveResearch.Arithmetic.sum_cap _ _ (by positivity) hG
    intro s hs
    apply DiAdditiveResearch.Arithmetic.sum_cap _ _ (by positivity) (by simpa [Nat.card_Icc] using hL)
    intro a ha
    by_cases hw : radialWeight s.1 a = 0
    · simp only [hw,Complex.ofReal_zero,zero_mul,norm_zero]; positivity
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg (T g s a)) (radialWeight_norm_le ..)).trans
    apply DiAdditiveResearch.Arithmetic.sum_cap _ _ hE (hK s hs)
    intro k hk
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (freq_coefficient_norm hk)).trans (hF g hg s hs a ha hw k hk)
  change ‖(4:ℂ)*∑ g ∈ h.divisors, V g‖ ≤ _
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  calc _ ≤ 4*(h.divisors.card*(484*M^2*(20*M*(15000*M^4*E)))) :=
         mul_le_mul_of_nonneg_left (DiAdditiveResearch.Arithmetic.sum_cap _ _ (by positivity) le_rfl hV) (by norm_num)
       _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem wide_dual_error {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ B : ℝ) (W : ℝ → ℂ), 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^2 → 0 ≤ B →
      ContDiff ℝ 2 W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) → (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) →
      (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      ‖dualBoxSum h M Δ η W-finiteDualBoxSum h M Δ η W‖ ≤ C*h.divisors.card*B := by
  obtain ⟨D,hD,H⟩ := wide_transverse_cutoff he 8
  refine ⟨2323200000*D,by positivity,?_⟩
  intro h M Δ B W hΔ hΔM hh hB hW hs hv hd
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  let F (g : ℕ) (s : ℕ × ℕ) (a : ℕ) (k : ℤ) := ∫ x in (M/2)..(4*M), radialDual W h g a k (2^s.2) x
  let G (g : ℕ) (s : ℕ × ℕ) (a : ℕ) (k : ℤ) := ∫ x in (M/2)..(4*M),
    finiteRadialDual W h g a k (2^s.2) x (transverseCutoff M η (2^s.2) g s.1 k)
  let E := 4*M*(D*B/M^8)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hb (g : ℕ) (hg : g ∈ h.divisors) (s : ℕ × ℕ) (hgrid : s ∈ radialGrid (weilDivisorLimit M h g))
      (a : ℕ) (ha : a ∈ Finset.Icc 1 (weilDivisorLimit M h g)) (hw : radialWeight s.1 a ≠ 0)
      (k : ℤ) (_hk : k ∈ boxFrequencies (gridCutoff M Δ η g s)) : ‖F g s a k-G g s a k‖ ≤ E := by
    obtain ⟨ha0,ha'⟩ := Finset.mem_Icc.mp ha
    have hg0 := Nat.pos_of_mem_divisors hg
    have hR : 0 < (2:ℝ)^s.2 := by positivity
    exact integrate_uniform_tail hM0 _ _ (radialDual_integrable W hW h g a hg0 ha0 hM0 hR k hs)
      (finiteRadialDual_integrable W hW h g a hg0 ha0 hM0 hR k _) (by positivity)
      (fun x hx => H W (hW.of_le (by norm_num)) h g a k s.1 s.2 hΔ hΔM hh hg0 ha0 ha'
        (Finset.mem_product.mp hgrid).2 hw hx (hv x hx) (hd x hx))
  change ‖weightedBoxSum h M Δ η F-weightedBoxSum h M Δ η G‖ ≤ _
  rw [weightedBoxSum_sub]
  refine (wide_weighted_bound h hM hΔ he' hh hE _ hb).trans_eq ?_
  dsimp only [E]
  field_simp [hM0.ne']
  ring

set_option maxHeartbeats 800000 in
theorem wide_transverse_count {M Δ η : ℝ} (hm : 1 ≤ M) (hΔ : 1 ≤ Δ) (he : η ≤ 1) {h g i j : ℕ}
    (hh : (h:ℝ) ≤ M^2) (hg : 0 < g) (hgM : g ∈ h.divisors) (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g))
    {k : ℤ} (hk : k ∈ boxFrequencies (gridCutoff M Δ η g (i,j))) :
    let K := transverseCutoff M η (2^j) g i k
    ((Finset.Icc (-⌊K⌋) ⌊K⌋).card:ℝ) ≤ 1000000*M^5 := by
  let N := weilDivisorLimit M h g
  have hN : (N:ℝ) ≤ 20*M := (wide_dual_counts hm hΔ he hh hg hgM).1
  have sc (t : ℕ) (ht : t ∈ radialScales N) : 2*(2:ℝ)^t ≤ 84*M := by
    have ht' := (box_scale_size ht).2
    push_cast at ht';linarith
  have hM4 := one_le_pow₀ (n:=4) hm
  have hM5 := one_le_pow₀ (n:=5) hm
  have hp := (Real.rpow_le_rpow_of_exponent_le hm he).trans_eq (Real.rpow_one _)
  have hbox := wide_grid_cutoff hm hΔ he hh hgM hs
  have kabs : |(k:ℝ)| ≤ 7056*M^4 := by
    apply le_trans _ hbox
    have hb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    rw [← Int.cast_abs,←Int.le_floor,abs_le]
    exact ⟨by linarith [hb.1],hb.2⟩
  let K := transverseCutoff M η (2^j) g i k
  have hR : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hπR : 1 ≤ 2*Real.pi*(2:ℝ)^j := by
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact hπ.trans (le_mul_of_one_le_right (by positivity) hR)
  have hgR : 1 ≤ (g:ℝ)*((2:ℝ)^j)^2 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) (one_le_pow₀ hR)
  have hk' : K ≤ 451584*M^5 := by
    refine max_le (by linarith) (max_le ?_ ?_)
    · apply (div_le_self (by positivity) hgR).trans
      calc 64*|(k:ℝ)| *M ≤ 64*(7056*M^4)*M := by gcongr
           _ = _ := by ring
    · apply (mul_le_mul (div_le_self (by positivity) hπR) hp (by positivity) (by positivity)).trans
      have ht := mul_le_mul_of_nonneg_right (sc i (Finset.mem_product.mp hs).1) (zero_le_one.trans hm)
      have h2 : M^2 ≤ M^5 := pow_le_pow_right₀ hm (by decide)
      nlinarith only [ht,h2,hM5]
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  apply (frequency_set_count (Finset.Icc (-⌊K⌋) ⌊K⌋) hK ?_).trans (by linarith only [hk',hM5])
  intro l hl
  rw [← Int.cast_abs,← Int.le_floor,abs_le]
  exact ⟨by linarith [(Finset.mem_Icc.mp hl).1],(Finset.mem_Icc.mp hl).2⟩

end UniformDivisor.Spectral
end
end

/-! ## Wide Separated -/

section
/-!
Summation of the separated and overlong frequencies.

Adapted from DeshouillersIwaniec1982AdditiveDivisor2over3 parts 032 and 035
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 800000 in
theorem wide_saved_modes (P : ℕ → ℕ × ℕ → ℤ → ℤ → Prop) (W : ℝ → ℂ) (h : ℕ)
    {D M Δ η B : ℝ} (hD : 0 ≤ D) (hΔ : 1 ≤ Δ) (hΔM : Δ ≤ M) (he : η ≤ 1) (hh : (h:ℝ) ≤ M^2) (hB : 0 ≤ B)
    (H : ∀ g ∈ h.divisors, ∀ s ∈ radialGrid (weilDivisorLimit M h g), ∀ k ∈ boxFrequencies (gridCutoff M Δ η g s),
      ∀ l, P g s k l → ‖frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l‖ ≤ D*B/M^11) :
    ‖modePortion W h M Δ η P‖ ≤ (4*484*15000*1000000*D)*h.divisors.card*B := by
  classical
  have hm := hΔ.trans hΔM
  have hm0 := zero_lt_one.trans_le hm
  let E := D*B/M^11
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let F (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  let L (g : ℕ) (s : ℕ × ℕ) (k : ℤ) :=
    let Y := transverseCutoff M η (2^s.2) g s.1 k
    (Finset.Icc (-⌊Y⌋) ⌊Y⌋).filter (P g s k)
  let Z := 484*M^2*(15000*M^4*(1000000*M^5*E))
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
        (2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ Z := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have counts := wide_dual_counts hm hΔ he hh hg0 hg
    have col (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) (k : ℤ)
        (hk : k ∈ boxFrequencies (gridCutoff M Δ η g s)) :
        ‖(2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ 1000000*M^5*E := by
      have hc : ((L g s k).card:ℝ) ≤ 1000000*M^5 :=
        (by
          dsimp only [L]
          exact_mod_cast Finset.card_filter_le _ _ : ((L g s k).card:ℝ) ≤
            ((Finset.Icc (-⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋) ⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋).card:ℝ)).trans
          (wide_transverse_count hm hΔ he hh hg0 hg hs hk)
      rw [norm_mul]
      refine (mul_le_mul (freq_coefficient_norm hk) (norm_sum_le ..) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      apply (Finset.sum_le_sum (g:=fun _ => E) (fun l hl =>
        H g hg s hs k hk l (Finset.mem_filter.mp hl).2)).trans
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hE
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g:=fun _ => 15000*M^4*(1000000*M^5*E)) (fun s hs => (norm_sum_le ..).trans
      ((Finset.sum_le_sum (fun k hk => col s hs k hk)).trans (by
        simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (counts.2.2 s hs) (by positivity : 0 ≤ 1000000*M^5*E))))).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,Z] using mul_le_mul_of_nonneg_right counts.2.1 (by positivity : 0 ≤ 15000*M^4*(1000000*M^5*E))
  unfold modePortion
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Z,E]
  field_simp [hm0.ne']

set_option maxHeartbeats 800000 in
theorem wide_separated_block {ν : ℝ} (hν : 0 < ν) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i j : ℕ) (k l : ℤ) (M Δ B : ℝ),
      0 < g → 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^2 → 0 ≤ B →
      (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) → (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      M^ν ≤ boxOscillation M (2^i) (2^j) g k l → separatedBox M (2^j) g k l →
      ‖frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l‖ ≤ C*B/M^P := by
  obtain ⟨n,hn⟩ := exists_nat_ge (((P:ℝ)+3)/ν)
  have hn' : (P:ℝ)+3 ≤ ν*n := by simpa only [mul_comm ν (n:ℝ)] using (div_le_iff₀ hν).mp hn
  obtain ⟨D,hD,H⟩ := separated_mode_power n
  obtain ⟨E,hE,HE⟩ := longitudinal_size_uniform
  refine ⟨3360*D*E,by positivity,?_⟩
  intro W hW h g i j k l M Δ B hg hΔ hΔM hh hB hv hd hgrid hbig hs
  let N := weilDivisorLimit M h g
  let R := (2:ℝ)^j
  have hM := hΔ.trans hΔM
  have hm0 := zero_lt_one.trans_le hM
  have hT : 0 < M^ν := Real.rpow_pos_of_pos hm0 _
  have hp : M^(P+3) ≤ (M^ν)^n := by
    rw [← Real.rpow_mul_natCast hm0.le,← Real.rpow_natCast M (P+3)]
    apply Real.rpow_le_rpow_of_exponent_le hM
    simpa using hn'
  have hN : (N:ℝ) ≤ 20*M := (wide_limit hM hh hg).trans (by linarith)
  have hR : R ≤ 42*M := by
    have hb := (box_scale_size (Finset.mem_product.mp hgrid).2).2
    push_cast at hb; dsimp [R]; change (2:ℝ)^j ≤ 2*((N:ℝ)+1) at hb;linarith
  let G (x : ℝ) := ∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x
  let Y := (E*B)*(42*M*D)/M^(P+3)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have each (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
      ‖(radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤ Y := by
    have hz := H W h g i a k l M R x (M^ν) hg (Finset.mem_Icc.mp ha).1 hm0 (by positivity) hx hT hbig hs
    have hsize := (HE W hW h g a hg (Finset.mem_Icc.mp ha).1 (one_pos.trans_le hΔ) hΔM hx.1 (hv x hx) (hd x hx)).trans
      (div_le_self (mul_nonneg hE.le hB) hΔ)
    apply (le_div_iff₀ (by positivity : 0 < M^(P+3))).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (hz.trans
      (mul_le_mul hsize (mul_le_mul_of_nonneg_right hR hD) (by positivity) (by positivity)))
  have hb (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) : ‖G x‖ ≤ 20*M*Y := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun a ha => each x hx a ha)).trans
    simpa only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hN hY
  have ans := intervalIntegral.norm_integral_le_of_norm_le_const (a:=M/2) (b:=4*M) (f:=G) (C:=20*M*Y)
    (by intro x hx;rw [uIoc_of_le (by linarith)] at hx;exact hb x ⟨hx.1.le,hx.2⟩)
  apply ans.trans
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]
  calc _ ≤ 20*M*Y*(4*M) := by gcongr;linarith
       _ = _ := by dsimp only [Y];rw [pow_add];field_simp [hm0.ne'];ring

set_option maxHeartbeats 800000 in
theorem wide_separated_error {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h : ℕ) (M Δ η B : ℝ), 1 ≤ Δ → Δ ≤ M →
      η ≤ 1 → (h:ℝ) ≤ M^2 → 0 ≤ B → (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) →
      (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      ‖modePortion W h M Δ η (largeSeparated M (M^ν))‖ ≤ C*h.divisors.card*B := by
  classical
  obtain ⟨D,hD,H⟩ := wide_separated_block hν 11
  refine ⟨4*484*15000*1000000*D,by positivity,?_⟩
  intro W hW h M Δ η B hΔ hΔM he hh hB hv hd
  apply wide_saved_modes _ W h hD hΔ hΔM he hh hB
  intro g hg s hs k _ l hl
  exact H W hW h g s.1 s.2 k l M Δ B (Nat.pos_of_mem_divisors hg) hΔ hΔM hh hB hv hd hs hl.1.le hl.2

end UniformDivisor.Spectral
end
end

/-! ## Wide Stationary -/

section
/-!
Longitudinal decay for arbitrary shifts using the balanced profile.

Adapted from DeshouillersIwaniec1982AdditiveDivisor2over3 parts 034 and 035
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 800000 in
theorem wide_radius_decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h g a : ℕ) (k l : ℤ) (M Δ r R B : ℝ), 1 ≤ Δ → Δ ≤ M → 0 < r → 0 < R →
      0 < g → 0 < a → k ≠ 0 → 0 ≤ B → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      let q := (g:ℝ)*a*r
      ‖∫ x in M/2..4*M, radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))‖ ≤
        4*M*C*B*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by
  obtain ⟨C,hC,H⟩ := balanced_product_budget (n+1)
  refine ⟨C,hC,?_⟩
  intro h g a k l M Δ r R B hΔ hM hr hR hg ha hk hB W hW hsupport hleft hright hjet q
  have hm := one_pos.trans_le (hΔ.trans hM)
  have hd := one_pos.trans_le hΔ
  have hq : 0 < q := by dsimp only [q];positivity
  let p := balancedParameter h g a r M
  have hp : p ∈ coreParameterBox := balancedParameter_mem hm h g a r
  let G (x : ℝ) := W x*balancedProfile p (x/M)
  have hG : ContDiff ℝ ∞ G := hW.mul (balancedProfile_smooth.comp
    (f:=fun t : ℝ => (p,t/M)) (contDiff_const.prodMk (contDiff_id.div_const _)))
  have hcore : continuousRadialCore W h g a r = G := balanced_radial_model hm hr h g a hg ha W hsupport
  have zjet (x : ℝ) (he : W =ᶠ[𝓝 x] 0) (i : ℕ) : iteratedDeriv i G x = 0 := by
    have H0 : G =ᶠ[𝓝 x] 0 := by filter_upwards [he] with y hy;change W y*_ = 0;rw [show W y = 0 from hy,zero_mul]
    simpa using H0.iteratedDeriv_eq i
  let w (i : ℕ) := iteratedDeriv (i+1) G
  have htail := progression_fourier_decay (a:=M/2) (b:=4*M) (q:=q) (Δ:=Δ) (W:=C*B) (by linarith) hq hd k hk n w
    (fun i _ x _ => by dsimp only [w];rw [show iteratedDeriv (i+1+1) G = deriv (iteratedDeriv (i+1) G) from iteratedDeriv_succ];exact
      (hG.differentiable_iteratedDeriv (i+1) (by exact_mod_cast ENat.natCast_lt_top (i+1)) x).hasDerivAt)
    (fun i _ => (hG.continuous_iteratedDeriv (i+1) (by exact_mod_cast le_top)).continuousOn)
    (fun i _ => ⟨zjet _ hleft _,zjet _ hright _⟩)
    (fun x hx => by
      apply (le_div_iff₀ (pow_pos hd _)).mpr
      rw [mul_comm]
      apply le_trans _ (H hd hM hB p hp W hW hjet x hx)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΔ (Nat.le_succ n)) (norm_nonneg _))
  let J := ∫ x in M/2..4*M, w 0 x*eC (-((k:ℝ)*x/q))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] at htail
  have hj : ‖J‖ ≤ 4*M*C*B*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by
    change q⁻¹*‖J‖ ≤ _ at htail
    have ht := mul_le_mul_of_nonneg_left htail hq.le
    rw [← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul] at ht
    apply ht.trans
    have hrw : q * (((4*M-M/2)*(C*B)/q)*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n) =
        ((4*M-M/2)*(C*B))*(q/(2*Real.pi*Δ*|(k:ℝ)|))^n := by field_simp [hq.ne']
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (4*M-M/2)*(C*B) ≤ (4*M)*(C*B) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = _ := by ring
  have hrad : ‖radialTest (r/R)‖ ≤ 1 := by simpa [radialTest,radialWeight] using radialWeight_norm_le 0 (r/R)
  have eq : (∫ x in M/2..4*M, radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))) =
      (radialTest (r/R)* eC ((l:ℝ)*r/(a:ℝ)))*J := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    dsimp only
    rw [boundary_as_core_deriv W (hW.of_le (by norm_num)) h g a hg ha hr hR (show 0 < x by linarith [hx.1]),hcore]
    rw [show (-(k:ℝ)*x/((g:ℝ)*a))/r = -((k:ℝ)*x/q) by dsimp [q];ring]
    rw [eC_add]
    dsimp only [w,Nat.zero_add,J];rw [iteratedDeriv_one];ring
  rw [eq,norm_mul,norm_mul,norm_eC,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hrad).trans hj

set_option maxHeartbeats 800000 in
theorem wide_longitudinal_block {ν : ℝ} (hν : 0 < ν) (P : ℕ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → ∀ (h g i j : ℕ) (k l : ℤ) (M Δ B : ℝ),
      0 < g → k ≠ 0 → 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^2 → 0 ≤ B →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) → overLong Δ (M^ν) g (i,j) k →
      ‖frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l‖ ≤ C*B/M^P := by
  obtain ⟨n,hn⟩ := exists_nat_ge (((P:ℝ)+3)/ν)
  have hn' : (P:ℝ)+3 ≤ ν*n := by simpa only [mul_comm ν (n:ℝ)] using (div_le_iff₀ hν).mp hn
  obtain ⟨D,hD,H⟩ := wide_radius_decay n
  refine ⟨n,13440*D,by positivity,?_⟩
  intro W hW h g i j k l M Δ B hg hk hΔ hΔM hh hB hs hleft hright hjet hgrid hlarge
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let N := weilDivisorLimit M h g
  let T := M^ν
  let V := 4*M*D*B/M^(P+3)
  have hM := hΔ.trans hΔM
  have hm := zero_lt_one.trans_le hM
  have ht : 0 < T := Real.rpow_pos_of_pos hm _
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hd := zero_lt_one.trans_le hΔ
  have hk0 : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hp : M^(P+3) ≤ T^n := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_natCast M (P+3)]
    apply Real.rpow_le_rpow_of_exponent_le hM;simpa using hn'
  have hN : (N:ℝ) ≤ 20*M := (wide_limit hM hh hg).trans (by linarith)
  have hR' : R ≤ 42*M := by
    have he := (box_scale_size (Finset.mem_product.mp hgrid).2).2;push_cast at he
    change R ≤ 2*((N:ℝ)+1) at he;linarith
  let Dens (a : ℕ) := (radialWeight i a:ℂ)
  let F (a : ℕ) (x : ℝ) := Dens a*modeAt W h g a k l R x
  let J (a : ℕ) (x r : ℝ) := radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))
  have each (a : ℕ) (ha : a ∈ Finset.Icc 1 N) : ‖∫ x in M/2..4*M,F a x‖ ≤ V*(4*R) := by
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    let _ : NeZero a := ⟨ha0.ne'⟩
    by_cases hw : radialWeight i a=0
    · simp only [F,Dens,hw,Complex.ofReal_zero,zero_mul,intervalIntegral.integral_zero,norm_zero];positivity
    have haA : (a:ℝ) ≤ 2*A := radialWeight_upper hw
    have he (r : ℝ) (hr : r ∈ Icc (R/2) (4*R)) : ‖∫ x in M/2..4*M,J a x r‖ ≤ V := by
      have hr0 : 0 < r := by linarith [hr.1]
      have hb := H h g a k l M Δ r R B hΔ hΔM hr0 hR hg ha0 hk hB W hW hs hleft hright hjet
      let q := (g:ℝ)*a*r
      have hq0 : 0 < q := by dsimp only [q];positivity
      have hq1 : q*T ≤ Δ*|(k:ℝ)| := by
        apply le_trans _ hlarge
        have hprod := mul_le_mul haA hr.2 hr0.le (by positivity : 0 ≤ 2*A)
        change (g:ℝ)*a*r*T ≤ 8*(g:ℝ)*A*R*T
        nlinarith only [mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (g:ℝ)*T)]
      have hq2 : q/(2*Real.pi*Δ*|(k:ℝ)|) ≤ T⁻¹ := by
        rw [← one_div,div_le_div_iff₀ (by positivity) ht]
        have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
        nlinarith only [hq1,mul_le_mul_of_nonneg_right hpi (mul_nonneg hd.le hk0.le)]
      have hpow := pow_le_pow_left₀ (by positivity) hq2 n
      rw [inv_pow] at hpow
      have hdec := hpow.trans (inv_anti₀ (pow_pos hm _) hp)
      apply hb.trans
      dsimp only [V]
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 4*M*D*B)
    have hG := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (C:=V)
      (f:=fun r => ∫ x in M/2..4*M,J a x r)
      (by intro r hr;rw [uIoc_of_le (by linarith)] at hr;exact he r ⟨hr.1.le,hr.2⟩)
    rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at hG
    have hswap := actual_boundary_swap W (hW.of_le (by norm_num)) h g a hg hm hR k l
    change (∫x in M/2..4*M,∫r in R/2..4*R,J a x r) = _ at hswap
    have fmul : F a = fun x => (Dens a*((a:ℂ)⁻¹*conj (DiAdditiveResearch.Signed.signedKl a (k*((h/g:ℕ):ℤ)) l))) *
        ∫r in R/2..4*R,J a x r := by
      funext x; simp only [F,modeAt,dite_eq_right ha0.ne',dualMode,J];ring
    rw [fmul,intervalIntegral.integral_const_mul,hswap,norm_mul]
    have coeff := mul_le_mul (radialWeight_norm_le i a) (norm_density_kl a (k*((h/g:ℕ):ℤ)) l) (norm_nonneg _) zero_le_one
    rw [← norm_mul,one_mul] at coeff
    exact (mul_le_of_le_one_left (norm_nonneg _) coeff).trans (hG.trans (mul_le_mul_of_nonneg_left (by linarith) hV))
  have hi (a : ℕ) (ha : a ∈ Finset.Icc 1 N) := (modeAt_integrable W (hW.of_le (by norm_num)) h g a hg
    (Finset.mem_Icc.mp ha).1 hm hR k l).const_mul (Dens a)
  change ‖∫x in M/2..4*M,∑ a ∈ Finset.Icc 1 N,F a x‖ ≤ _
  rw [intervalIntegral.integral_finsetSum (f:=F) hi]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum each).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul hN (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (by norm_num : 0 ≤ (4:ℝ))) hV)
    (by positivity) (by positivity)).trans_eq ?_
  dsimp only [V]
  rw [pow_add];field_simp [hm.ne'];ring

set_option maxHeartbeats 800000 in
theorem wide_stationary_error {ν : ℝ} (hν : 0 < ν) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → ∀ (h : ℕ) (M Δ η B : ℝ),
      1 ≤ Δ → Δ ≤ M → η ≤ 1 → (h:ℝ) ≤ M^2 → 0 ≤ B →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖modePortion W h M Δ η (stationaryMode M (M^ν)) - modePortion W h M Δ η (retainedMode M Δ (M^ν))‖ ≤ C*h.divisors.card*B := by
  obtain ⟨n,D,hD,H⟩ := wide_longitudinal_block hν 11
  refine ⟨n,4*484*15000*1000000*D,by positivity,?_⟩
  intro W hW h M Δ η B hΔ hΔM he hh hB hs hL hR hjet
  let Q (g : ℕ) (s : ℕ × ℕ) (k _l : ℤ) := overLong Δ (M^ν) g s k
  rw [modePortion_split W h M Δ η (stationaryMode M (M^ν)) Q]
  change ‖(_ + modePortion W h M Δ η (retainedMode M Δ (M^ν))) - _‖ ≤ _
  rw [add_sub_cancel_right]
  apply wide_saved_modes _ W h hD hΔ hΔM he hh hB
  intro g hg s hgrid k hk l hp
  exact H W hW h g s.1 s.2 k l M Δ B (Nat.pos_of_mem_divisors hg) (Finset.mem_erase.mp hk).1
    hΔ hΔM hh hB hs hL hR hjet hgrid hp.2

end UniformDivisor.Spectral
end
end

/-! ## Spectral Split -/

section
/-! Separation of the two weak portions and the stationary portion.
All cutoff costs are uniform in the shift. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped Topology ContDiff

def low (h : ℕ) (M Δ ν : ℝ) :=
  modePortion (sharpWindow M Δ) h M Δ 1 (weakMode M (M^ν)) +
  modePortion (sharpWindow M Δ) h M Δ 1 (smallZeroMode M (M^ν))

def high (h : ℕ) (M Δ ν : ℝ) :=
  modePortion (sharpWindow M Δ) h M Δ 1 (retainedMode M Δ (M^ν))

set_option maxHeartbeats 800000 in
theorem split_modes {ν : ℝ} (hn : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ : ℝ), (h:ℝ) ≤ M^2 → 1 ≤ Δ → Δ ≤ M →
      ‖residual h M Δ - (low h M Δ ν + high h M Δ ν)‖ ≤ C*h.divisors.card := by
  obtain ⟨n,A,hA,HA⟩ := wide_smooth_boxes (by norm_num : (0:ℝ)<1)
  obtain ⟨B,hB,HB⟩ := wide_dual_error (by norm_num : (0:ℝ)<1) le_rfl
  obtain ⟨D,hD,HD⟩ := wide_separated_error hn
  obtain ⟨k,E,hE,HE⟩ := wide_stationary_error hn
  obtain ⟨U,hU,H⟩ := sharpWindow_jets (max (n+2) (k+1))
  refine ⟨(A+B+D+E)*U,by positivity,?_⟩
  intro h M Δ hh hd hm
  have hM := hd.trans hm
  have hM0 := one_pos.trans_le hM
  have hd0 := one_pos.trans_le hd
  let W := sharpWindow M Δ
  obtain ⟨hW,-,hs,hL,hR⟩ := sharpWindow_data hM0 hd0 hm
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by decide)
  have hw (x : ℝ) (_ : x ∈ Icc (M/2) (4*M)) : ‖W x‖ ≤ U := by
    simpa only [pow_zero,one_mul,iteratedDeriv_zero] using H (M:=M) hd0 0 (by omega) x
  have hj (x : ℝ) (_ : x ∈ Icc (M/2) (4*M)) : Δ*‖deriv W x‖ ≤ U := by
    simpa only [pow_one,iteratedDeriv_one] using H (M:=M) hd0 1 (by omega) x
  have a := HA h hd hm hh hU W hW hs hL hR (fun i hi x _ => H hd0 i (by omega) x)
  rw [smoothBoxSum_eq_dualBoxSum hM0 W hW2 hs hL.eq_of_nhds hR.eq_of_nhds h] at a
  have b := HB h M Δ U W hd hm hh hU hW2 hs hw hj
  have d := HD W (hW.of_le (by norm_num)) h M Δ 1 U hd hm le_rfl hh hU hw hj
  have e := HE W hW h M Δ 1 U hd hm le_rfl hh hU hs hL hR
    (fun i hi x _ => H hd0 i (by omega) x)
  let u := dualBoxSum h M Δ 1 W
  let v := finiteDualBoxSum h M Δ 1 W
  let z := modePortion W h M Δ 1 (largeSeparated M (M^ν))
  let s := modePortion W h M Δ 1 (stationaryMode M (M^ν))
  have eq : v = low h M Δ ν + (z+s) := finite_region_split W hW2 h hM0 Δ 1 (M^ν)
  have eq' : residual h M Δ - (low h M Δ ν + high h M Δ ν) =
      (residual h M Δ - u) + (u - v) + (z + (s - high h M Δ ν)) := by rw [eq]; ring
  rw [eq']
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_)
  exact (add_le_add (add_le_add a b) (add_le_add d e)).trans_eq (by ring)

theorem low_smooth {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ : ℝ), 1 ≤ h → (h:ℝ) ≤ M → 1 ≤ Δ → Δ ≤ M →
      ‖low h M Δ ν‖ ≤ C*h.divisors.card*(h:ℝ)^(1/4:ℝ)*M^(1/2+18*ν) := by
  obtain ⟨A,hA,a⟩ := weak_portion hn hn'
  obtain ⟨B,hB,b⟩ := weak_zero_portion hn hn'
  obtain ⟨V,hV,HV⟩ := sharpWindow_variation
  refine ⟨(A+B)*V,by positivity,?_⟩
  intro h M Δ hh hu hd hm
  have hM := hd.trans hm
  have hM0 := one_pos.trans_le hM
  have hD := one_pos.trans_le hd
  have w : ContDiff ℝ 2 (sharpWindow M Δ) := (sharpWindow_data hM0 hD hm).1.of_le (by decide)
  have v := HV hM0 hD hm
  have v0 := cutoffVariation_nonneg (sharpWindow M Δ) hM0.le
  have p := a h hh _ w M Δ 1 hM hu
  have q := b h hh _ w M Δ 1 hM hu
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have pq : (h:ℝ)^(1/4+ν)*M^(1/2+17*ν) ≤ (h:ℝ)^(1/4:ℝ)*M^(1/2+18*ν) := by
    rw [Real.rpow_add hp]
    calc
      _ ≤ (h:ℝ)^(1/4:ℝ)*M^ν*M^(1/2+17*ν) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add hM0]; congr 2;ring
  apply (norm_add_le ..).trans ((add_le_add p q).trans _)
  change _ * cutoffVariation (sharpWindow M Δ) M + _ * cutoffVariation (sharpWindow M Δ) M ≤ _
  calc
    _ = (A+B)*h.divisors.card*((h:ℝ)^(1/4+ν)*M^(1/2+17*ν))*cutoffVariation (sharpWindow M Δ) M := by ring
    _ ≤ (A+B)*h.divisors.card*((h:ℝ)^(1/4:ℝ)*M^(1/2+18*ν))*V :=
        mul_le_mul (mul_le_mul_of_nonneg_left pq (by positivity)) v v0 (by positivity)
    _ = _ := by ring

theorem low_bound {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ : ℝ), 1 ≤ h → (h:ℝ) ≤ M → 1 ≤ Δ → Δ ≤ M →
      ‖low h M Δ ν‖ ≤ C*h.divisors.card*budget M h*M^(18*ν) := by
  obtain ⟨C,hC,H⟩ := low_smooth hn hn'
  refine ⟨C,hC,?_⟩
  intro h M Δ hh hu hd hm
  have m := hd.trans hm
  have mp := one_pos.trans_le m
  apply (H h M Δ hh hu hd hm).trans
  rw [Real.rpow_add mp,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_max_right ..

theorem high_bound {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ (h : ℕ) (Δ : ℝ),
      (h:ℝ) ≤ M^2 → budget M h * M^(2*ν) ≤ Δ → Δ ≤ M →
      ‖high h M Δ ν‖ ≤ C*h.divisors.card*budget M h*M^(21*ν) := by
  obtain ⟨A,hA,a⟩ := uniform_global_retained_power hn (by linarith) hn (by linarith)
  obtain ⟨V,hV,HV⟩ := sharpWindow_variation
  refine ⟨A*V,by positivity,?_⟩
  filter_upwards [a,eventually_ge_atTop (1:ℝ)] with M H hm
  intro h Δ hh hd hu
  have hp := one_pos.trans_le hm
  have hbudget : 0 < budget M h := one_pos.trans_le (budget_ge hm)
  have dp := (Real.rpow_pos_of_pos hp _).trans_le (budget_width hm hn hd)
  have w : ContDiff ℝ 2 (sharpWindow M Δ) := (sharpWindow_data hp dp hu).1.of_le (by decide)
  have v := HV hp dp hu
  have p := H h hh Δ 1 hd le_rfl _ w
  have q := Real.rpow_le_rpow_of_exponent_le hm (by linarith : 13*ν/2+14*ν ≤ 21*ν)
  apply p.trans
  calc _ ≤ A*h.divisors.card*budget M h*M^(21*ν)*V :=
            mul_le_mul (mul_le_mul_of_nonneg_left q (by positivity)) v
              (cutoffVariation_nonneg _ hp.le) (by positivity)
       _ = _ := by ring

end UniformDivisor.Spectral
end
end
