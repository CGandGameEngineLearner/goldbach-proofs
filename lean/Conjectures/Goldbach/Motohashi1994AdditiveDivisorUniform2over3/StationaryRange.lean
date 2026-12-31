import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SpectralWeights
-- SPDX-License-Identifier: Apache-2.0

/-! Uniform estimates in the range containing the stationary point.
All bounds keep the dependence on the shift. -/

/-! ## Band Cost -/

section
/-!
The sparse row saves a fourth root of the shift in the cost. The
additional length of the column is controlled by the square of the
spectral height and the common divisor.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set DiAdditiveResearch.Arithmetic

def loss (Y Q K : ℝ) := √(Y^2+Q)*√(Y^2+K)/Y^2

theorem loss_nonneg (Y Q K : ℝ) : 0 ≤ loss Y Q K := by unfold loss; positivity

theorem band_parameters {Y M A g H K x : ℝ}
    (hm : 0 < M) (hg : 1 ≤ g) (hH : 1/2 ≤ H) (hK : 1/2 ≤ K)
    (hx : M/2 ≤ x) (ha : A^2 ≤ 200*M)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*x*H*K) : H*K ≤ 400*g*Y^2 := by
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have gp : 0 < g := by linarith
  have xp : 0 < x := by linarith
  have hc : 1 ≤ (16*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (16*Real.pi-1)]
  apply le_of_mul_le_mul_right _ hm
  nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hp.le kp.le),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x*H*K),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Y^2*g),eq]

set_option maxHeartbeats 700000 in
theorem band_cost {Y M R g d H K : ℝ} (hy : 1 ≤ Y) (hm : 0 < M)
    (hg : 1 ≤ g) (hd : 0 < d) (hH : 0 < H) (hK : 0 < K)
    (kb : H*K ≤ 400*g*Y^2) (bal : K*g*R^2 ≤ 128*H*M) :
    (loss Y (√d) (4*K*(d*H)/d) * (R*√(Y*K/H)))^2 ≤
      1601*128*M*(Y+√(g*d)) := by
  have gp := one_pos.trans_le hg
  have hY := one_pos.trans_le hy
  have a : Y^2+4*K*(d*H)/d ≤ 1601*g*Y^2 := by
    rw [show 4*K*(d*H)/d=4*(H*K) by field_simp]
    nlinarith only [kb,mul_le_mul_of_nonneg_right hg (sq_nonneg Y)]
  have b : Y^2+√d ≤ (Y+√(g*d))*Y := by
    have hh := Real.sqrt_le_sqrt (le_mul_of_one_le_left hd.le hg)
    rw [add_mul,sq]
    exact add_le_add le_rfl (hh.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hy))
  unfold loss
  simp only [mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ Y^2+√d),
    Real.sq_sqrt (by positivity : 0 ≤ Y^2+4*K*(d*H)/d),Real.sq_sqrt (by positivity : 0 ≤ Y*K/H)]
  calc
    _ ≤ (Y+√(g*d))*Y*(1601*g*Y^2)/(Y^2)^2 * (R^2*(Y*K/H)) := by gcongr
    _ = 1601 * (K*g*R^2) * (Y+√(g*d)) / H := by field_simp
    _ ≤ 1601 * (128*H*M) * (Y+√(g*d)) / H := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 650000 in
theorem spectral_height {Y M A R g H K Δ T x : ℝ}
    (hm : 0 < M) (hA : 0 < A) (hR : 0 < R) (hg : 0 < g) (hH : 0 < H)
    (hK : 0 < K) (hΔ : 0 < Δ) (hx : x ≤ 4*M)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M) (cut : Δ*H ≤ 8*g*A*R*T) :
    Y*Δ ≤ 4096*Real.pi*M*T := by
  have id : Y*g*A*R ≤ 512*Real.pi*M*H := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = Y^2*g*A^2*(g*R^2) := by ring
      _ = (16*Real.pi)^2*x*H*(K*g*R^2) := by rw [eq]; ring
      _ ≤ (16*Real.pi)^2*(4*M)*H*(128*H*M) := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (Real.pi*M*H)]
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos (mul_pos hg hA) hR) hH)
  calc
    _ = (Y*g*A*R)*(Δ*H) := by ring
    _ ≤ (512*Real.pi*M*H)*(8*g*A*R*T) := mul_le_mul id cut (by positivity) (by positivity)
    _ = _ := by ring

def sieveConstant := √(1601*128*(4096*Real.pi+1))

theorem sieveConstant_nonneg : 0 ≤ sieveConstant := Real.sqrt_nonneg _

theorem spectral_cost {Y M A R g d H K Δ x ν : ℝ}
    (hy : 1 ≤ Y) (hm : 1 ≤ M) (hA : 0 < A) (hR : 0 < R) (hg : 1 ≤ g) (hd : 0 < d)
    (hH : 1/2 ≤ H) (hK : 1/2 ≤ K) (hΔ : M^(2/3:ℝ) ≤ Δ) (hν : 0 < ν)
    (hx : x ∈ Icc (M/2) (4*M)) (ha : A^2 ≤ 200*M)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M)
    (cut : Δ*H ≤ 8*g*A*R*M^ν) :
    loss Y (√d) (4*K*(d*H)/d) * (R*√(Y*K/H)) ≤ sieveConstant*budget M (g*d)*M^(ν/2) := by
  have hm0 := one_pos.trans_le hm
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have gp := one_pos.trans_le hg
  have dp := (Real.rpow_pos_of_pos hm0 _).trans_le hΔ
  have hY := one_pos.trans_le hy
  have kb := band_parameters hm0 hg hH hK hx.1 ha eq
  have y := spectral_height hm0 hA hR gp hp kp dp hx.2 eq bal cut
  have y' : Y ≤ 4096*Real.pi*M^(1/3+ν) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm0 (2/3:ℝ))
    refine ((mul_le_mul_of_nonneg_left hΔ hY.le).trans y).trans_eq ?_
    rw [mul_assoc (4096*Real.pi) (M^(1/3+ν)), ← Real.rpow_add hm0,
      show (1/3:ℝ)+ν+2/3=1+ν by ring,Real.rpow_add hm0,Real.rpow_one,mul_assoc]
  have b0 : 0 < budget M (g*d) := one_pos.trans_le (budget_ge hm)
  obtain ⟨a,b⟩ := budget_square (f:=g*d) hm0 (by positivity)
  have a' := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ M^ν)
  have b' := b.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hm hν.le))
  rw [Real.rpow_add hm0] at y'
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg sieveConstant_nonneg b0.le) (by positivity))
  apply (band_cost hy hm0 hg hd hp kp kb bal).trans
  have id : (M^(ν/2))^2 = M^ν := by rw [sq,←Real.rpow_add hm0,add_halves]
  unfold sieveConstant
  rw [mul_pow,mul_pow,id,Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left a' Real.pi_pos.le,b',mul_le_mul_of_nonneg_left y' hm0.le]

end UniformDivisor.Spectral
end
end

/-! ## Wide Axes -/

section
/-!
Uniform polynomial ranges for divisor pairs and radial boxes. Adapted from
DeshouillersIwaniec1982AdditiveDivisor2over3 parts 012, 061 and 063
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem wide_divisor_range {M X : ℝ} (hm : 1 ≤ M) (hmx : M ≤ X) {h g : ℕ}
    (hh : (h:ℝ) ≤ X) (hg : 0 < g) :
    let N := weilDivisorLimit M h g
    (N:ℝ)^2*g ≤ 20*X ∧ (N:ℝ)^2 ≤ 20*X ∧
      ∀ a ≤ N, ∀ r ≤ N, (weilAPModulus g a r:ℝ) ≤ 20*X := by
  let N := weilDivisorLimit M h g
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg0 := one_pos.trans_le hg'
  have hf : (N:ℝ) ≤ 2*Real.sqrt (4*M+h)/g := Nat.floor_le (by positivity)
  have h := (le_div_iff₀ hg0).mp hf
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  have hN : (N:ℝ)^2*g ≤ 20*X := by
    apply (mul_le_mul_of_nonneg_left (le_self_pow₀ hg' (by decide : (2:ℕ) ≠ 0)) (sq_nonneg (N:ℝ))).trans
    linarith
  refine ⟨hN,(le_mul_of_one_le_right (sq_nonneg _) hg').trans hN,?_⟩
  intro a ha r hr
  unfold weilAPModulus
  push_cast
  have hle := mul_le_mul (by exact_mod_cast ha : (a:ℝ) ≤ N) (by exact_mod_cast hr : (r:ℝ) ≤ N) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (by nlinarith only [mul_le_mul_of_nonneg_right hle hg0.le,hN])

theorem wide_axes {M X : ℝ} (hm : 1 ≤ M) (hmx : M ≤ X) {h g i j : ℕ}
    (hh : (h:ℝ) ≤ X) (hg : g ∈ h.divisors)
    (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g)) :
    (2^i:ℝ)^2 ≤ 200*X ∧ (2^j:ℝ)^2 ≤ 200*X ∧ (g:ℝ)*2^i*2^j ≤ 200*X := by
  let N := weilDivisorLimit M h g
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hgX : (g:ℝ) ≤ X := (by exact_mod_cast Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hh
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
  have hN : (N:ℝ)^2*g ≤ 20*X := (wide_divisor_range hm hmx hh hg0).1
  have bound (k : ℕ) (hk : k ∈ radialScales N) : (g:ℝ)*(2^k:ℝ)^2 ≤ 200*X := by
    have ht := (box_scale_size hk).2
    push_cast at ht
    have a : (2^k:ℝ)^2 ≤ 8*((N:ℝ)^2+1) := by
      nlinarith only [pow_le_pow_left₀ (by positivity) ht 2,sq_nonneg ((N:ℝ)-1)]
    nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) g),hgX,hN,hm,hmx]
  have ha := bound i (Finset.mem_product.mp hs).1
  have hr := bound j (Finset.mem_product.mp hs).2
  refine ⟨(le_mul_of_one_le_left (sq_nonneg _) hg1).trans ha,(le_mul_of_one_le_left (sq_nonneg _) hg1).trans hr,?_⟩
  nlinarith only [ha,hr,mul_le_mul_of_nonneg_left (sq_nonneg ((2:ℝ)^i-2^j)) (Nat.cast_nonneg (α:=ℝ) g)]

set_option maxHeartbeats 750000 in
theorem wide_polynomial_ranges {M g d A R H K Y T Δ x : ℝ}
    (hm : 1600 ≤ M) (hmπ : 4*(16*Real.pi)^2 ≤ M) (hg : 1 ≤ g)
    (hdM : d ≤ M^2) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hT : 0 ≤ T) (hTM : T ≤ M)
    (hΔ : 1 ≤ Δ) (hx : x ≤ 4*M^2) (harea : g*A*R ≤ 200*M^2)
    (yid : Y^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M) (cut : Δ*H ≤ 8*g*A*R*T) :
    H ≤ M^4 ∧ K ≤ M^6 ∧ (d*H+1)*Y ≤ M^14 ∧ (K+1)*Y ≤ M^14 := by
  have hm1 : 1 ≤ M := by linarith
  have m0 : 0 ≤ M := by linarith
  have g0 : 0 ≤ g := by linarith
  have A0 : 0 ≤ A := by linarith
  have R0 : 0 ≤ R := by linarith
  have hH' : H ≤ M^4 := by
    calc H ≤ Δ*H := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hΔ hH
         _ ≤ 8*g*A*R*T := cut
         _ = 8*(g*A*R)*T := by ring
         _ ≤ 8*(200*M^2)*M := mul_le_mul (mul_le_mul_of_nonneg_left harea (by norm_num)) hTM hT (by positivity)
         _ ≤ M^4 := by nlinarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg m0 3)]
  have rh : 1 ≤ R^2 := one_le_pow₀ hR
  have ah : 1 ≤ A^2 := one_le_pow₀ hA
  have k0 : K ≤ K*g*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg rh) hK]
  have k' : K ≤ M^6 := by
    calc K ≤ 128*H*M := k0.trans bal
         _ ≤ 128*M^4*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH' (by norm_num)) m0
         _ ≤ M^6 := by nlinarith only [mul_le_mul_of_nonneg_right (show 128 ≤ M by linarith) (pow_nonneg m0 5)]
  have q' : d*H ≤ M^6 := (mul_le_mul hdM hH' hH (sq_nonneg M)).trans_eq (by ring)
  have y : Y^2 ≤ M^13 := by
    calc Y^2 ≤ Y^2*g*A^2 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg ah) (sq_nonneg Y)]
         _ = (16*Real.pi)^2*x*H*K := yid
         _ ≤ ((16*Real.pi)^2*(4*M^2))*M^4*M^6 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hH' hH (by positivity)) k' hK (by positivity)
         _ ≤ M^13 := by nlinarith only [mul_le_mul_of_nonneg_right hmπ (pow_nonneg m0 12)]
  have y' : Y ≤ M^7 := le_of_sq_le_sq ((y.trans (pow_le_pow_right₀ hm1 (show 13 ≤ 14 by decide))).trans_eq (by ring)) (by positivity)
  have m6 : 1 ≤ M^6 := one_le_pow₀ hm1
  have bnd (a : ℝ) (ha : a ≤ M^6) : (a+1)*Y ≤ M^14 := by
    calc (a+1)*Y ≤ (2*M^6)*M^7 := mul_le_mul (by linarith) y' hY (by positivity)
         _ ≤ M^14 := by nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith) (pow_nonneg m0 13)]
  exact ⟨hH',k',bnd _ q',bnd _ k'⟩

open Classical in
set_option maxHeartbeats 700000 in
theorem wide_frequency_cap {h g i j : ℕ} {M Δ η T : ℝ} (hm : 1600 ≤ M) (hh : (h:ℝ) ≤ M^2)
    (hg : g ∈ h.divisors) (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g))
    (hΔ : 1 ≤ Δ) (he : η ≤ 1) {k : ℤ} (hk : k∈boxFrequencies (gridCutoff M Δ η g (i,j))) :
    k ≠ 0 ∧ k.natAbs ≤ ⌊M^6⌋₊ ∧ ∀ l,retainedMode M Δ T g (i,j) k l → l.natAbs ≤ ⌊M^6⌋₊ := by
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  have hm1 : 1 ≤ M := by linarith
  have mpos := zero_lt_one.trans_le hm1
  have hg0 := Nat.pos_of_mem_divisors hg
  have area := (wide_axes hm1 (le_self_pow₀ hm1 (by decide)) hh hg hs).2.2
  have den : 1 ≤ 2*Real.pi*Δ := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hΔ
  have tM : M^η ≤ M := (Real.rpow_le_rpow_of_exponent_le hm1 he).trans_eq (Real.rpow_one _)
  have bound : gridCutoff M Δ η g (i,j) ≤ M^4 := by
    apply max_le (one_le_pow₀ hm1) _
    calc _ ≤ ((g:ℝ)*(2*A)*(2*R))*M := mul_le_mul (div_le_self (by dsimp only [A,R];positivity) den) tM (Real.rpow_nonneg mpos.le _) (by dsimp only [A,R];positivity)
         _ = 4*(g*A*R)*M := by ring
         _ ≤ 4*(200*M^2)*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left area (by norm_num)) mpos.le
         _ ≤ M^4 := by nlinarith only [mul_le_mul_of_nonneg_right (show 800 ≤ M by linarith) (pow_nonneg mpos.le 3)]
  have mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
  have ab : |k| ≤ ⌊gridCutoff M Δ η g (i,j)⌋ := abs_le.mpr ⟨by omega,mem.2⟩
  have ku : |(k:ℝ)| ≤ M^4 := (by exact_mod_cast ab : |(k:ℝ)| ≤ (⌊gridCutoff M Δ η g (i,j)⌋:ℤ)).trans ((Int.floor_le _).trans bound)
  have k6 := ku.trans (pow_le_pow_right₀ hm1 (by decide : 4 ≤ 6))
  refine ⟨(Finset.mem_erase.mp hk).1,Nat.le_floor (by simpa only [Nat.cast_natAbs,Int.cast_abs] using k6),?_⟩
  intro l ret
  have lb := (lt_of_not_ge fun he => ret.1.2 (Or.inr (Or.inl he))).le
  change |(l:ℝ)| *g*R^2 ≤ 64*|(k:ℝ)| *M at lb
  have r1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have gr := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg0 : (1:ℝ) ≤ g) (one_le_pow₀ r1 : 1 ≤ R^2)
  apply Nat.le_floor
  rw [Nat.cast_natAbs,Int.cast_abs]
  calc |(l:ℝ)| ≤ |(l:ℝ)| *g*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left gr (abs_nonneg (l:ℝ))]
       _ ≤ 64*|(k:ℝ)| *M := lb
       _ ≤ 64*M^4*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ku (by norm_num)) mpos.le
       _ ≤ M^6 := by nlinarith only [mul_le_mul_of_nonneg_right (show 64 ≤ M by linarith) (pow_nonneg mpos.le 5)]

open Classical in
set_option maxHeartbeats 600000 in
theorem wide_signed_rows (W : ℝ → ℂ) (h g i j : ℕ) {M Δ η T : ℝ} (hm : 1600 ≤ M) (hh : (h:ℝ) ≤ M^2)
    (hg : g∈h.divisors) (hs : (i,j)∈radialGrid (weilDivisorLimit M h g)) (hΔ : 1 ≤ Δ) (he : η ≤ 1) :
    let S := boxFrequencies (gridCutoff M Δ η g (i,j))
    let N := ⌊M^6⌋₊
    let L (k : ℤ) := transverseCutoff M η (2^j) g i k
    (∑ k∈S,(2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l∈(Finset.Icc (-⌊L k⌋) ⌊L k⌋).filter (retainedMode M Δ T g (i,j) k),
      frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l) =
    weightedFrequencySum W h g i j M Δ T false (signedRows S N false) (Finset.Icc 1 N) +
    weightedFrequencySum W h g i j M Δ T true (signedRows S N true) (Finset.Icc 1 N) := by
  dsimp only
  let S := boxFrequencies (gridCutoff M Δ η g (i,j))
  let N := ⌊M^6⌋₊
  let P := retainedMode M Δ T g (i,j)
  let L (k : ℤ) := Finset.Icc (-⌊transverseCutoff M η (2^j) g i k⌋) ⌊transverseCutoff M η (2^j) g i k⌋
  let F := frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j)
  let Z (k : ℤ) := (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l∈(L k).filter (P k),F k l
  have cap (k : ℤ) (hk : k ∈ S) := wide_frequency_cap (T:=T) hm hh hg hs hΔ he hk
  have rows := signed_rows_total S N Z (fun k hk => ⟨(cap k hk).1,(cap k hk).2.1⟩)
  have row (f : Bool) : (∑ u∈signedRows S N f,Z (orientedK f u)) =
      weightedFrequencySum W h g i j M Δ T f (signedRows S N f) (Finset.Icc 1 N) := by
    unfold weightedFrequencySum
    apply Finset.sum_congr rfl
    intro u hu
    let k := orientedK f u
    obtain ⟨um,km⟩ := Finset.mem_filter.mp hu
    have cols := signed_cols_total (L k) (P k) (F k) f u N (Finset.mem_Icc.mp um).1
      (fun l _ hp => (cap k km).2.2 l hp) (fun l hp => by
        have nn : ¬0 ≤ (k:ℝ)*l := fun e => hp.1.2 (Or.inl e)
        exact_mod_cast lt_of_not_ge nn) (fun l hp => retained_transverse_mem (η:=η) (Nat.pos_of_mem_divisors hg) hp)
    change (2*(Real.pi:ℂ)*I*k)⁻¹*(∑ l∈(L k).filter (P k),F k l) = _
    rw [cols,Finset.mul_sum];apply Finset.sum_congr rfl
    intro b _
    by_cases pb : P k (orientedL f b)
    · change _ = if P k (orientedL f b) then _ else _;rw [ite_eq_left pb,ite_eq_left pb];rfl
    · change _ = if P k (orientedL f b) then _ else _;rw [ite_eq_right pb,ite_eq_right pb,mul_zero]
  exact rows.trans (congrArg₂ (·+·) (row false) (row true))

end UniformDivisor.Spectral
end
end

/-! ## Wide Height -/

section
/-!
The height of the spectral interval is determined by max(z,τ/2),
while the oscillatory weight is determined by z alone. Keep both
parameters through the square-root cancellation.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set DiAdditiveResearch.Arithmetic

theorem budget_root {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) (hh : f ≤ M^2) :
    √f ≤ budget M f := by
  have h := one_pos.trans_le hm
  have a : √f ≤ M := Real.sqrt_le_iff.mpr ⟨h.le,hh⟩
  apply le_of_sq_le_sq _ (zero_le_one.trans (budget_ge hm))
  rw [sq];exact (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg f)).trans (budget_square h hf).2

theorem effective_height {g d f H K A x : ℝ} (hg : 0 < g) (hd : 0 < d)
    (hx : 0 < x) (hh : 0 < H) (hk : 0 < K) (ha : 0 < A) (eq : g*d = f) :
    let τ := 2*Real.pi*√(d*H*K)/A
    let z := √(x/f)*τ
    (8*max z (τ/2))^2*g*A^2 = (16*Real.pi)^2*(max x (f/4))*H*K := by
  have hf := (mul_pos hg hd).trans_eq eq
  have h : 0 < max x (f/4) := hx.trans_le (le_max_left ..)
  intro τ z
  have ht : 0 < τ := by dsimp only [τ];positivity
  have he : √(max x (f/4)/f)*τ = max z (τ/2) := by
    have H : Monotone (fun y : ℝ => √(y/f)*τ) := fun _ _ h => mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hf.le)) ht.le
    have H' : √((f/4)/f)*τ = τ/2 := by
      rw [show f/4/f = 1/4 by field_simp,
        show √((1:ℝ)/4) = 1/2 by rw [Real.sqrt_div (by norm_num)];norm_num]
      ring
    exact H.map_max.trans (congrArg (max z) H')
  rw [←he]
  exact physical_Y_square hg hd h hh hk ha eq

theorem wide_parameters {Y M f A g H K x : ℝ}
    (hm : 0 < M) (hg : 1 ≤ g) (hh : 0 < H) (hk : 0 < K)
    (hx : M/2 ≤ x) (ha : A^2 ≤ 200*max M f)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*(max x (f/4))*H*K) : H*K ≤ 400*g*Y^2 := by
  have hp := one_pos.trans_le hg
  have h0 : 0 < max M f := hm.trans_le (le_max_left ..)
  have hc : 2 ≤ (16*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (16*Real.pi-1)]
  have hd : max M f ≤ 4*max x (f/4) :=
    max_le (by linarith [le_max_left x (f/4)]) (by linarith [le_max_right x (f/4)])
  have hq : 0 ≤ max x (f/4) := by linarith
  apply le_of_mul_le_mul_right _ h0
  nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hh.le hk.le),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ max x (f/4)*H*K),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Y^2*g),eq]

theorem effective_ratio {Y Z M f g A H K x : ℝ}
    (hm : 0 < M) (hf : 0 < f) (hg : 0 < g) (ha : 0 < A) (hz : 0 < Z)
    (hx : M/2 ≤ x)
    (eq : Y^2*g*A^2 = (16*Real.pi)^2*max x (f/4)*H*K)
    (eq' : Z^2*g*A^2 = (16*Real.pi)^2*x*H*K) :
    Y^2/Z ≤ (1+f/M)*Z := by
  have h : Y^2*x = Z^2*(max x (f/4)) := by
    apply mul_right_cancel₀ (by positivity : g*A^2 ≠ 0)
    linear_combination x*eq - (max x (f/4))*eq'
  have hx' : 0 < x := by linarith
  have hq : max x (f/4) ≤ (1+f/M)*x := by
    rw [add_mul,one_mul]
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ f/M by positivity)
    rw [show f/M*(M/2)=f/2 by field_simp] at hh
    linarith
  rw [div_le_iff₀ hz]
  apply le_of_mul_le_mul_right _ hx'
  nlinarith only [h,mul_le_mul_of_nonneg_left hq (sq_nonneg Z)]

set_option maxHeartbeats 600000 in
theorem wide_ratio_bound {Y Z M f T Δ : ℝ}
    (hm : 1 ≤ M) (hf : 0 < f) (hh : f ≤ M^2) (ht : 1 ≤ T)
    (hz : 1 ≤ Z) (hd : budget M f ≤ Δ)
    (ratio : Y^2/Z ≤ (1+f/M)*Z) (hZ : Z*Δ ≤ 4096*Real.pi*M*T) :
    (Y^2+√f)/Z ≤ (4096*Real.pi*(M^(1/3:ℝ)+√f)+√f)*T := by
  have hm0 := one_pos.trans_le hm
  have ht0 := one_pos.trans_le ht
  have hz0 := one_pos.trans_le hz
  have hd0 := one_pos.trans_le ((budget_ge hm).trans hd)
  have hM : M ≤ M^(1/3:ℝ)*Δ := by
    have h1 := (show M^(2/3:ℝ) ≤ budget M f from le_max_left ..).trans hd
    have e : M^(1/3:ℝ)*M^(2/3:ℝ) = M := by rw [←Real.rpow_add hm0];norm_num
    exact e.ge.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hF : f ≤ √f*Δ := by
    have a := (budget_root hm hf.le hh).trans hd
    exact (Real.mul_self_sqrt hf.le).ge.trans (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg f))
  rw [add_div,add_mul]
  apply add_le_add _ ((div_le_self (Real.sqrt_nonneg f) hz).trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg f) ht))
  apply ratio.trans
  apply le_of_mul_le_mul_right _ hd0
  calc
    _ = (1+f/M)*(Z*Δ) := by ring
    _ ≤ (1+f/M)*(4096*Real.pi*M*T) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = 4096*Real.pi*(M+f)*T := by field_simp
    _ ≤ 4096*Real.pi*(M^(1/3:ℝ)*Δ+√f*Δ)*T := by gcongr
    _ = _ := by ring

end UniformDivisor.Spectral
end
end

/-! ## Profile Height -/

section
/-! Cost of the interpolated mass through the stationary range. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set

def profile (M f : ℝ) := size M f^(1/3:ℝ) + size M f^(1/4:ℝ)*f^(1/8:ℝ)

theorem base_le_profile {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) :
    M^(2/3:ℝ) ≤ profile M f := by
  have hs := one_pos.trans_le (size_one hm hf)
  exact (one_third_le hm hf).trans (le_add_of_nonneg_right (by positivity))

theorem profile_ge {M : ℝ} {f : ℕ} (hm : 1 ≤ M) : 1 ≤ profile M f :=
  (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans (base_le_profile hm (Nat.cast_nonneg _))

theorem profile_width {ν M Δ : ℝ} {f : ℕ} (hm : 1 ≤ M) (hn : 0 < ν)
    (hd : profile M f * M^(2*ν) ≤ Δ) : M^(2/3:ℝ) ≤ Δ :=
  (base_le_profile hm (Nat.cast_nonneg _)).trans ((le_mul_of_one_le_right
    (zero_le_one.trans (profile_ge hm)) (Real.one_le_rpow hm (by positivity))).trans hd)

theorem profile_cube {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) : size M f ≤ (profile M f)^3 := by
  have hs := one_pos.trans_le (size_one hm hf)
  calc
    _ = (size M f ^ (1/3:ℝ))^3 := by rw [←Real.rpow_mul_natCast hs.le];norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _

theorem profile_weight {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) :
    √(size M f) * f^(1/4:ℝ) ≤ (profile M f)^2 := by
  have hs := one_pos.trans_le (size_one hm hf)
  calc
    _ = (size M f ^ (1/4:ℝ)*f^(1/8:ℝ))^2 := by
      rw [mul_pow,←Real.rpow_mul_natCast hs.le,←Real.rpow_mul_natCast hf,Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _

theorem profile_core (M f : ℝ) : profile M f = core M f := rfl

theorem ratio_scaled {Y Z M f : ℝ} (hm : 0 < M) (hf : 0 < f) (hz : 0 < Z)
    (ratio : Y^2/Z ≤ (1+f/M)*Z) :
    M*Y ≤ √(size M f)*Z := by
  have hs : 0 ≤ size M f := by unfold size; positivity
  have h := (div_le_iff₀ hz).mp ratio
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hs]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg M)).trans_eq
  unfold size
  field_simp

set_option maxHeartbeats 750000 in
theorem ratio_profile {Y Z M f T Δ : ℝ} (hm : 1 ≤ M) (hf : 0 < f)
    (ht : 1 ≤ T) (hz : 1 ≤ Z) (hd : profile M f ≤ Δ)
    (ratio : Y^2/Z ≤ (1+f/M)*Z) (hZ : Z*Δ ≤ 4096*Real.pi*M*T) :
    M*((Y^2+Y*f^(1/4:ℝ))/Z) ≤ (4096*Real.pi+1)*(profile M f)^2*T := by
  have mp := one_pos.trans_le hm
  have tp := one_pos.trans_le ht
  have zp := one_pos.trans_le hz
  have bp := (Real.rpow_pos_of_pos mp _).trans_le (base_le_profile hm hf.le)
  have dp := bp.trans_le hd
  have a : M*(Y^2/Z) ≤ 4096*Real.pi*(profile M f)^2*T := by
    apply le_of_mul_le_mul_right _ dp
    calc
      _ ≤ M*((1+f/M)*Z)*Δ := by gcongr
      _ = M*(1+f/M)*(Z*Δ) := by ring
      _ ≤ M*(1+f/M)*(4096*Real.pi*M*T) := by gcongr
      _ = 4096*Real.pi*size M f*T := by unfold size;field_simp
      _ ≤ 4096*Real.pi*(profile M f)^3*T := by
        have := profile_cube hm hf.le
        gcongr
      _ = 4096*Real.pi*(profile M f)^2*T*profile M f := by ring
      _ ≤ _ := by gcongr
  have b : M*(Y*f^(1/4:ℝ)/Z) ≤ (profile M f)^2*T := by
    rw [←mul_div_assoc,div_le_iff₀ zp]
    calc
      _ = M*Y*f^(1/4:ℝ) := by ring
      _ ≤ √(size M f)*Z*f^(1/4:ℝ) := mul_le_mul_of_nonneg_right (ratio_scaled mp hf zp ratio) (by positivity)
      _ = (√(size M f)*f^(1/4:ℝ))*Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((profile_weight hm hf.le).trans (le_mul_of_one_le_right (sq_nonneg _) ht)) zp.le
  rw [add_div,mul_add]
  linarith only [a,b]

end UniformDivisor.Spectral
end
end

/-! ## Profile Domain -/

section
/-!
The spectral scale retains both the argument and the modulation up to h ≤ M².

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem profile_uniform_stationary_sieve_domain {ν : ℝ} (hν : 0 < ν) (_hν' : ν < 1/6) :
    ∃ N : ℕ, 6 ≤ N ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
      g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      profile M h * M^(2*ν) ≤ Δ → M/2 ≤ x → 1/2 ≤ H → 1/2 ≤ K →
      H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
      retainedMode M Δ (M^ν) g (i,j) k l →
      let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
      let v := Real.sqrt (x/(h:ℝ))
      0 < τ ∧ 1 ≤ |v*τ| ∧ Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := by
  obtain ⟨N,hN,Habs⟩ := DiAdditiveResearch.Signed.uniform_absorption_order (show 0 < ν/2 by linarith)
  refine ⟨max N 6,le_max_right ..,?_⟩
  filter_upwards [eventually_ge_atTop (42:ℝ),
    (tendsto_rpow_atTop (show 0 < ν/2 by linarith)).eventually_ge_atTop 4] with M hbase hpow
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' hret
  have hm42 := hbase
  have hm1 : 1 ≤ M := by linarith
  have hm := zero_lt_one.trans_le hm1
  have hhm : (h:ℝ) ≤ M^2 := shift
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hgd : g*(h/g)=h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hd0 : 0 < h/g := Nat.div_pos (Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)) hg0
  have hgd' : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast hgd
  let A := (2:ℝ)^i
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/A
  let v := Real.sqrt (x/(h:ℝ))
  have hA : 0 < A := by dsimp [A];positivity
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  have dpos := (Real.rpow_pos_of_pos hm _).trans_le (profile_width hm1 hν hΔ)
  have hp := retained_spectral_parameters hm.le (Real.rpow_nonneg hm.le _) dpos
    (Nat.cast_pos.mpr hd0) hg0 hx H0 K0 hk hk' hl hl' hret
  dsimp only at hp;rw [hgd'] at hp
  change 0 < τ ∧ τ*Δ ≤ 128*Real.pi*Real.sqrt ((h:ℝ)*M)*M^ν ∧ M^ν ≤ 4*|v*τ| at hp
  have zlarge : M^(ν/2) ≤ |v*τ| := by
    have id : M^ν = M^(ν/2)*M^(ν/2) := by rw [←Real.rpow_add hm];congr 1;ring
    have he := mul_le_mul_of_nonneg_right hpow (show 0 ≤ M^(ν/2) by positivity)
    linarith [show 4*M^(ν/2) ≤ M^ν by rw [id];exact he,hp.2.2]
  have hs' := (box_scale_size (Finset.mem_product.mp hs).1).2
  let L := weilDivisorLimit M h g
  have hL : (L:ℝ) ≤ 6*M := wide_limit hm1 hhm hg0
  push_cast at hs'
  have hA' : A ≤ 42*M := by change A ≤ 2*((L:ℝ)+1) at hs';linarith
  have h1 : (1:ℝ) ≤ ((h/g:ℕ):ℝ) := by exact_mod_cast hd0
  have hhk : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ)≤1/2) H0.le]
  have hr : 1/2 ≤ Real.sqrt (((h/g:ℕ):ℝ)*H*K) := Real.le_sqrt_of_sq_le (by
    nlinarith only [hhk,mul_le_mul_of_nonneg_right h1 (show 0 ≤ H*K by positivity)])
  have hu : 2 ≤ 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K) := by
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have big : 2 ≤ τ*M^2 := by
    dsimp only [τ];rw [div_mul_eq_mul_div,le_div_iff₀ hA]
    nlinarith only [hA',mul_le_mul_of_nonneg_right hm42 hm.le,mul_le_mul_of_nonneg_right hu (sq_nonneg M)]
  obtain ⟨hz,hab⟩ := Habs hm1 hp.1 big zlarge
  exact ⟨hp.1,hz,hab.trans (pow_le_pow_right₀ hz (Nat.sub_le_sub_right (le_max_left ..) _))⟩

set_option maxHeartbeats 1300000 in
theorem profile_uniform_retained_arithmetic_rectangle (hmass : HybridMass) {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → profile M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool),
    (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let R := (2:ℝ)^j
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    let Y := 8*max z (τ/2)
    ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
      D*(R*windowBudget W x/Real.sqrt (z/2))*((2+max 0 (Real.log (2/τ)))/Y*
      Real.sqrt (C*(Y^2+Y*((h/g:ℕ):ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
      Real.sqrt (C*(Y^2+4*K*Q/((h/g:ℕ):ℝ))*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨N,hN,HD⟩ := profile_uniform_stationary_sieve_domain hν hν'
  obtain ⟨C,hC,S⟩ := profile_sparse_arithmetic_rectangle hmass hε hε'
  obtain ⟨A,hA,HA⟩ := uniform_mixed_jets true N
  obtain ⟨E,hE,HE⟩ := uniform_mixed_jets false 6
  refine ⟨C,4*windowConstant A E,hC,mul_nonneg (by norm_num) (windowConstant_nonneg hA hE),?_⟩
  filter_upwards [HD,eventually_ge_atTop (1:ℝ)] with M dom hm
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  have hg' := Nat.pos_of_mem_divisors hg
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hd := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg'
  have eq : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hM := zero_lt_one.trans_le hm
  have hx0 : 0 < x := by linarith [hx.1]
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  let R := (2:ℝ)^j
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let V := v*τ/2
  have hR : 0 < R := by dsimp [R];positivity
  have dom' := dom h shift g i j k l Δ H K x hg hs hΔ hx.1 hH hK uk ku bl lb hret
  change 0 < τ ∧ 1 ≤ |z| ∧ Real.sqrt (2/τ) ≤ |z|^(N-1) at dom'
  have hz0 : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) dom'.1
  rw [abs_of_pos hz0] at dom'
  have ev : |v*τ|=z := by
    dsimp only [v];rw [eq,mul_assoc];change |orientation flip*z|=z
    cases flip <;> simp only [orientation,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,abs_neg,abs_of_pos hz0]
  have eV : |V|=z/2 := by dsimp only [V];rw [abs_div,ev,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have V0 : V ≠ 0 := abs_pos.mp (by rw [eV];positivity)
  have rho := stationary_band_radius hM hx hg' H0 K0 uk ku bl lb hret
  have hpR := rho 1 1
  have coord : boundedCoordinate 1=1 := (boundedCoordinate_eq (by norm_num : (1:ℝ) ∈ Icc 1 (3/2))).2
  change p*Real.sqrt (boundedCoordinate 1/boundedCoordinate 1) ∈ Icc (1/32:ℝ) 32 at hpR
  simp [coord] at hpR
  have hp : p ∈ Icc (0:ℝ) 64 := ⟨by linarith [hpR.1],by linarith [hpR.2]⟩
  have hr (a b : ℝ) : p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64 :=
    ⟨by linarith [(rho a b).1],by linarith [(rho a b).2]⟩
  have B0 : 0 ≤ windowBudget W x := by dsimp [windowBudget];positivity
  let T := R*windowBudget W x/Real.sqrt |V|
  have hT : 0 ≤ T := by dsimp [T];positivity
  have H₁ := HA W h g i R x p V hx0 hR.le V0 hp hr
  have H₂ := HE W h g i R x p V hx0 hR.le V0 hp hr
  have hab : Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := ev ▸ dom'.2.2
  have out := S W hW h g i M R x H K hM hx hR H0 K0 hg' hd U B flip hu hb hU hB N (T*A) (T*E) hN
    (mul_nonneg hT hA) (mul_nonneg hT hE) hH (ev ▸ dom'.2.1) hab
    (fun j hj t ht => by
      rw [show T*A = R*windowBudget W x*A/Real.sqrt |V| by dsimp only [T];ring]
      exact H₁ j hj t ht)
    (fun j hj t ht => by
      rw [show T*E = R*windowBudget W x*E/Real.sqrt |V| by dsimp only [T];ring]
      exact H₂ j hj t ht)
  dsimp only at out ⊢
  rw [windowConstant_factor,show |orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))*τ|=z from ev] at out
  dsimp only [T] at out;rw [eV] at out
  apply out.trans_eq
  dsimp only [R,z,τ];ring

def profile_sparseRectangleCost (C D R wt z τ Q K d ε : ℝ) :=
  let Y := 8*max z (τ/2)
  D*(R*wt/Real.sqrt (z/2))*((2+max 0 (Real.log (2/τ)))/Y*
    Real.sqrt (C*(Y^2+Y*d^(1/4:ℝ))*((Q+1)*Y)^ε)*Real.sqrt (C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε))

set_option maxHeartbeats 1300000 in
theorem profile_uniform_masked_arithmetic_bound (hmass : HybridMass) {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → profile M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      2*((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ)+1:ℝ)*profile_sparseRectangleCost C D (2^j) (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε *
      Real.sqrt (∑ u ∈ U,‖frequencyCoeff flip u‖^2)*Real.sqrt (B.card:ℝ) := by
  classical
  obtain ⟨C,D,hC,hD,HC⟩ := profile_uniform_retained_arithmetic_rectangle hmass hν hν' hε hε'
  obtain ⟨N,hN,HD⟩ := profile_uniform_stationary_sieve_domain hν hν'
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [HC,HD,eventually_ge_atTop (1:ℝ)] with M main dom hM
  intro h shift g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  let Q := ((h/g:ℕ):ℝ)*H
  let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let R := (2:ℝ)^j
  let cost := profile_sparseRectangleCost C D R (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε
  let F (u b : ℕ) := frequencyCoeff flip u*∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) R x
  let P (u b : ℕ) := retainedMode M Δ (M^ν) g (i,j) (orientedK flip u) (orientedL flip b)
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hx0 : 0 < x := by linarith [hx.1]
  have hK0 : 0 < K := by linarith
  have hH0 : 0 < H := by linarith
  have dH := dom h shift g i j k l Δ H K x hg hgrid hΔ hx.1 hH hK uk ku bl lb hret
  have hτ : 0 < τ := dH.1
  have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) hτ
  have hQ : 0 ≤ Q := by dsimp only [Q];positivity
  have hcost : 0 ≤ cost := by dsimp only [cost,profile_sparseRectangleCost,windowBudget,R];positivity
  have rect (A : Finset ℕ) (hA : A ⊆ U) (B' : Finset ℕ) (hB' : B' ⊆ B) :
      ‖rectangleForm F A B'‖ ≤ cost*Real.sqrt (∑ u ∈ A,‖frequencyCoeff flip u‖^2)*Real.sqrt (∑ _b ∈ B',(1:ℝ)) := by
    have out := main h shift g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW A B' flip
      (fun u h => hu _ (hA h)) (fun b h => hb _ (hB' h)) (fun u h => hU _ (hA h)) (fun b h => hB _ (hB' h))
    have eq : rectangleForm F A B'=arithmeticRectangle W h g i M R x flip A B' := by simp only [rectangleForm,arithmeticRectangle,F,Finset.mul_sum]
    rw [eq];apply out.trans_eq
    let Y := 8*max z (τ/2)
    have pQ : 0 ≤ C*(Y^2+Y*((h/g:ℕ):ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε := by dsimp only [Y];positivity
    have pK : 0 ≤ C*(Y^2+4*K*Q/((h/g:ℕ):ℝ))*((K+1)*Y)^ε := by dsimp only [Y];positivity
    change _ = profile_sparseRectangleCost C D R (windowBudget W x) z τ Q K ((h/g:ℕ):ℝ) ε*_*_
    dsimp only [profile_sparseRectangleCost]
    rw [Real.sqrt_mul pQ,Real.sqrt_mul pK];simp only [Finset.sum_const,nsmul_eq_mul,mul_one];ring
  have rank (b : ℕ) (h : b ∈ B) : 0 ≤ b ∧ b < 0+2^(Nat.log 2 ⌊2*K⌋₊+1) := by
    have upper : b ≤ ⌊2*K⌋₊ := Nat.le_floor (by linarith [(div_le_iff₀ hK0).mp (hB b h).2])
    exact ⟨Nat.zero_le _,by simpa only [zero_add] using upper.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) _)⟩
  have conv (u : ℕ) (hu' : u∈U) (a : ℕ) (_ : a∈B) (b : ℕ) (hb' : b∈B) (c : ℕ) (_ : c∈B)
      (pa : P u a) (pc : P u c) (e₁ : a ≤ b) (e₂ : b ≤ c) : P u b := by
    apply retained_fiber_convex (k:=orientedK flip u) (a:=orientedL flip a) (c:=orientedL flip c) _ pa pc
    · cases flip <;> simpa [orientedL] using e₁
    · cases flip <;> simpa [orientedL] using e₂
    · have up := hu u hu';have bp := hb b hb';cases flip <;> simp [orientedL,orientedK] <;> positivity
  have bound := interval_sieve F id P (fun u => ‖frequencyCoeff flip u‖^2) (fun _ => (1:ℝ))
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) hcost (Nat.log 2 ⌊2*K⌋₊+1) 0 U B rank conv rect
  simpa only [maskedArithmeticRectangle,F,P,R,Finset.sum_const,nsmul_eq_mul,mul_one] using bound

end UniformDivisor.Spectral
end
end

/-! ## Profile Cost -/

section
/-! The cost of one stationary rectangle, with unrestricted ratio of shift to scale. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set DiAdditiveResearch.Arithmetic

set_option maxHeartbeats 700000 in
theorem profile_effective_cost_sq {Y Z M R g d H K : ℝ} (hy : 0 < Y) (hz : 0 < Z) (hm : 0 < M)
    (hg : 1 ≤ g) (hd : 0 < d) (hh : 0 < H) (hk : 0 < K)
    (hb : H*K ≤ 400*g*Y^2) (bal : K*g*R^2 ≤ 128*H*M) :
    (loss Y (Y*d^(1/4:ℝ)) (4*K*(d*H)/d) * (R*Y/√Z*√(K/H)))^2 ≤
      1601*128*M*((Y^2+Y*(g*d)^(1/4:ℝ))/Z) := by
  have gp := one_pos.trans_le hg
  have a : Y^2+4*K*(d*H)/d ≤ 1601*g*Y^2 := by
    rw [show 4*K*(d*H)/d=4*(H*K) by field_simp]
    nlinarith only [hb,mul_le_mul_of_nonneg_right hg (sq_nonneg Y)]
  have b : d ≤ g*d := le_mul_of_one_le_left hd.le hg
  unfold loss
  simp only [mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ Y^2+Y*d^(1/4:ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ Y^2+4*K*(d*H)/d),Real.sq_sqrt (by positivity : 0 ≤ K/H),
    Real.sq_sqrt hz.le]
  calc
    _ ≤ (Y^2+Y*(g*d)^(1/4:ℝ))*(1601*g*Y^2)/(Y^2)^2 * (R^2*Y^2/Z*(K/H)) := by gcongr
    _ = 1601*(K*g*R^2)*((Y^2+Y*(g*d)^(1/4:ℝ))/Z)/H := by field_simp
    _ ≤ 1601*(128*H*M)*((Y^2+Y*(g*d)^(1/4:ℝ))/Z)/H := by gcongr
    _ = _ := by field_simp

def profile_wideConstant := √(1601*128*(8192*Real.pi+1))
lemma profile_wideConstant_nonneg : 0 ≤ profile_wideConstant := Real.sqrt_nonneg _

set_option maxHeartbeats 700000 in
theorem profile_effective_cost {Y Z M A R g d H K Δ x ν f : ℝ}
    (hy : 0 < Y) (hz : 1 ≤ Z) (hm : 1 ≤ M) (hA : 0 < A) (hR : 0 < R)
    (hg : 1 ≤ g) (hd : 0 < d) (hH : 0 < H) (hK : 0 < K)
    (hΔ : profile M f ≤ Δ) (hn : 0 < ν) (hgd : g*d = f) (_hf : f ≤ M^2)
    (hx : x ∈ Icc (M/2) (4*M)) (ha : A^2 ≤ 200*max M f)
    (eq : Y^2*g*A^2=(16*Real.pi)^2*max x (f/4)*H*K)
    (eq' : Z^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M) (cut : Δ*H ≤ 8*g*A*R*M^ν) :
    loss Y (Y*d^(1/4:ℝ)) (4*K*(d*H)/d) * (R*Y/√Z*√(K/H)) ≤
      profile_wideConstant*profile M f*M^(ν/2) := by
  have hp := one_pos.trans_le hm
  have gp := one_pos.trans_le hg
  have zp := one_pos.trans_le hz
  have fp := (mul_pos gp hd).trans_eq hgd
  have bp := (Real.rpow_pos_of_pos hp _).trans_le (base_le_profile hm fp.le)
  have dp := bp.trans_le hΔ
  have T := Real.one_le_rpow hm hn.le
  have hb := wide_parameters hp hg hH hK hx.1 ha eq
  have a := spectral_height hp hA hR gp hH hK dp hx.2 eq' bal cut
  have b := effective_ratio hp fp gp hA zp hx.1 eq eq'
  have e := ratio_profile hm fp T hz hΔ b a
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg profile_wideConstant_nonneg bp.le) (by positivity))
  apply (profile_effective_cost_sq hy zp hp hg hd hH hK hb bal).trans
  rw [hgd,mul_pow,mul_pow,show (M^(ν/2))^2=M^ν by rw [sq,←Real.rpow_add hp,add_halves]]
  unfold profile_wideConstant
  rw [Real.sq_sqrt (by positivity)]
  linarith only [e,mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg (profile M f)))
    (Real.rpow_nonneg hp.le ν)]

end UniformDivisor.Spectral
end
end

/-! ## Profile Cell -/

section
/-!
Uniform stationary phase bound for a pair of frequency intervals.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem profile_separate_masked_cost {C D R w z τ Q K d ε H E S J : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hw : 0 ≤ w) (hz : 0 < z)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hd : 0 < d) (_hH : 0 < H) (_hlog : 0 ≤ 2+max 0 (Real.log (2/τ)))
    (e : E*S ≤ 2*√(K/H)) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (qj : ((Q+1)*(8*max z (τ/2)))^ε ≤ J) (kj : ((K+1)*(8*max z (τ/2)))^ε ≤ J) :
    profile_sparseRectangleCost C D R w z τ Q K d ε * E*S ≤
      8*C*D*loss (8*max z (τ/2)) ((8*max z (τ/2))*d^(1/4:ℝ)) (4*K*Q/d)*J*(2+max 0 (Real.log (2/τ)))*w*(R*(8*max z (τ/2))/√(8*z)*√(K/H)) := by
  let Y := 8*max z (τ/2)
  let F := loss Y (Y*d^(1/4:ℝ)) (4*K*Q/d)
  have hY : 0 < Y := by dsimp only [Y];positivity
  have hJ : 0 ≤ J := (Real.rpow_nonneg (by positivity) _).trans qj
  have hF : 0 ≤ F := loss_nonneg ..
  have big : 0 ≤ C*(F*Y^2)*J := by positivity
  have fac (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : ((a+1)*Y)^ε ≤ J) :
      √(C*(Y^2+b)*((a+1)*Y)^ε) ≤ √(C*(Y^2+b)*J) := by gcongr
  have sf : √(C*(Y^2+Y*d^(1/4:ℝ))*((Q+1)*Y)^ε)*√(C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε) ≤ C*(F*Y^2)*J := by
    apply (mul_le_mul (fac Q (Y*d^(1/4:ℝ)) hQ (by positivity) qj) (fac K (4*K*Q/d) hK (by positivity) kj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    have eq : F*Y^2 = √(Y^2+Y*d^(1/4:ℝ))*√(Y^2+4*K*Q/d) := div_mul_cancel₀ _ (by positivity)
    rw [eq,← Real.sqrt_mul (by positivity),
      show C*(Y^2+Y*d^(1/4:ℝ))*J*(C*(Y^2+4*K*Q/d)*J) = (C*J)^2*((Y^2+Y*d^(1/4:ℝ))*(Y^2+4*K*Q/d)) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity)]
    ring
  have pre : 0 ≤ D*(R*w/√(z/2))*((2+max 0 (Real.log (2/τ)))/Y) := by positivity
  have e' := mul_le_mul sf e (mul_nonneg hE hS) big
  have b := mul_le_mul_of_nonneg_left e' pre
  have sy : √(8*z) = 4*√(z/2) := by
    have id : 8*z = 16*(z/2) := by ring
    rw [id,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)];norm_num
  change _ ≤ 8*C*D*F*J*(2+max 0 (Real.log (2/τ)))*w*(R*Y/√(8*z)*√(K/H))
  calc
    _ = (D*(R*w/√(z/2))*((2+max 0 (Real.log (2/τ)))/Y))*
          ((√(C*(Y^2+Y*d^(1/4:ℝ))*((Q+1)*Y)^ε)*√(C*(Y^2+4*K*Q/d)*((K+1)*Y)^ε))*(E*S)) := by
            unfold profile_sparseRectangleCost;dsimp only [Y];ring
    _ ≤ _ := b
    _ = _ := by
      rw [sy]
      field_simp [hY.ne',(Real.sqrt_pos.mpr (by positivity : 0 < z/2)).ne'];ring

set_option maxHeartbeats 1300000 in
theorem profile_uniform_retained_cell_power (hmass : HybridMass) {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → profile M h * M^(2*ν) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      P*profile M h*M^(5*ν/2+14*ε)*windowBudget W x := by
  obtain ⟨C,D,hC,hD,Hrect⟩ := profile_uniform_masked_arithmetic_bound hmass hν hν' hε hε'
  let L := 2+8/(ν*Real.log 2)
  let G := 2+3/ν
  have hc := profile_wideConstant_nonneg
  have Lpos : 0 ≤ L := by dsimp only [L];have := Real.log_pos (by norm_num : (1:ℝ)<2);positivity
  have Gpos : 0 ≤ G := by dsimp only [G];positivity
  refine ⟨2*L*(8*C*D)*G*profile_wideConstant,by positivity,?_⟩
  obtain ⟨N,_,domain⟩ := profile_uniform_stationary_sieve_domain hν hν'
  filter_upwards [domain,Hrect,eventually_ge_atTop (1600:ℝ),eventually_ge_atTop (4*(16*Real.pi)^2)] with M dom Hrect hm hmπ
  intro h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let d : ℝ := (h/g:ℕ)
  let Q := d*H
  let τ := 2*Real.pi*√(Q*K)/A
  let z := √(x/(h:ℝ))*τ
  let Y := 8*max z (τ/2)
  let J := M^(14*ε)
  let w := windowBudget W x
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hhM : (h:ℝ) ≤ M^2 := shift
  have hx0 : 0 < x := by linarith [hx.1]
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hg' := Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)
  have hd0 := Nat.div_pos hg' hg0
  have hgd : (g:ℝ)*d = h := by dsimp only [d];exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
  have d1 : 1 ≤ d := by dsimp only [d];exact_mod_cast hd0
  have dM : d ≤ M^2 := (by dsimp only [d];exact_mod_cast Nat.div_le_self h g : d ≤ (h:ℝ)).trans hhM
  have A1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have R1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have Hp : 0 < H := by linarith
  have Kp : 0 < K := by linarith
  have Ap := zero_lt_one.trans_le A1
  have Rp := zero_lt_one.trans_le R1
  have dpos := zero_lt_one.trans_le d1
  have qpos : 0 ≤ Q := mul_nonneg dpos.le Hp.le
  have τpos : 0 < τ := by dsimp [τ,Q];positivity
  have zp : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh0))) τpos
  have yp : 0 < Y := by dsimp only [Y];positivity
  have hΔ' : M^(2/3:ℝ) ≤ Δ := profile_width hm1 hν hΔ
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans hΔ'
  have hT := Real.rpow_pos_of_pos hm0 ν
  have hTM : M^ν ≤ M := (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : ν ≤ 1)).trans_eq (Real.rpow_one _)
  have hm2 : M ≤ M^2 := le_self_pow₀ hm1 (by decide)
  have ha : A^2 ≤ 200*max M (h:ℝ) := (wide_axes hm1 (le_max_left ..) (le_max_right ..) hg hs).1
  have ar : (g:ℝ)*A*R ≤ 200*M^2 := (wide_axes hm1 hm2 hhM hg hs).2.2
  have yid : Y^2*g*A^2=(16*Real.pi)^2*max x ((h:ℝ)/4)*H*K :=
    effective_height (Nat.cast_pos.mpr hg0) dpos hx0 Hp Kp Ap hgd
  have zid : (8*z)^2*g*A^2=(16*Real.pi)^2*x*H*K := physical_Y_square (Nat.cast_pos.mpr hg0) dpos hx0 Hp Kp Ap hgd
  have xle : max x ((h:ℝ)/4) ≤ 4*M^2 := max_le (by linarith [hx.2]) (by linarith)
  obtain ⟨bal,cut⟩ := genuine_block_scales hm0 ((by norm_num : (0:ℝ) ≤ 1).trans Δ1) hk hk' hl ret
  obtain ⟨_,k6,q14,k14⟩ := wide_polynomial_ranges hm hmπ g1 dM A1 R1 Hp.le Kp.le yp.le hT.le hTM Δ1 xle ar yid bal cut
  have Jq := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (d*H+1)*Y) q14 hε.le
  have Jk := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (K+1)*Y) k14 hε.le
  have hτbound : 2/τ ≤ M^3 := by
    have hk2 : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ) ≤ 1/2) Hp.le]
    have root : 1/2 ≤ √(Q*K) := Real.le_sqrt_of_sq_le (by dsimp only [Q];nlinarith only [hk2,mul_le_mul_of_nonneg_right d1 (mul_nonneg Hp.le Kp.le)])
    have num : 2 ≤ 2*Real.pi*√(Q*K) := by nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left root Real.pi_pos.le]
    have hA : A ≤ 200*M^2 := by
      apply le_trans _ ar
      nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le g1 R1) Ap.le]
    have aτ : 2 ≤ A*τ := by dsimp only [τ];field_simp;linarith only [num]
    apply (div_le_iff₀ τpos).mpr
    apply aτ.trans (mul_le_mul_of_nonneg_right (hA.trans _) τpos.le)
    nlinarith only [mul_le_mul_of_nonneg_right (show 200 ≤ M by linarith) (sq_nonneg M)]
  have logs := mask_log_cost hν (by linarith : 3 ≤ M) Kp.le k6 τpos hτbound
  have en := band_energy_product Hp Kp U B flip hu hb hu' hb'
  have wpos : 0 ≤ w := by dsimp only [w,windowBudget];positivity
  have hz : 1 ≤ 8*z := by
    have e : 1 ≤ |z| := (dom h shift g i j k l Δ H K x hg hs hΔ hx.1 hH hK hk hk' hl hl' ret).2.1
    rw [abs_of_pos zp] at e
    linarith
  have logpos := le_max_left 0 (Real.log (2/τ))
  have lc : 0 ≤ 2+max 0 (Real.log (2/τ)) := by linarith
  have cost := profile_separate_masked_cost hC.le hD Rp.le wpos zp qpos Kp.le dpos Hp lc en
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) Jq Jk
  let F := loss Y (Y*d^(1/4:ℝ)) (4*K*Q/d)
  have Fpos : 0 ≤ F := loss_nonneg ..
  have sc' : F*(R*Y/√(8*z)*√(K/H)) ≤ profile_wideConstant*profile M h*M^(ν/2) := by
    have bΔ : profile M h ≤ Δ := (le_mul_of_one_le_right
      (zero_le_one.trans (profile_ge hm1)) (Real.one_le_rpow hm1 (by positivity))).trans hΔ
    exact profile_effective_cost yp hz hm1 Ap Rp g1 dpos Hp Kp bΔ hν hgd hhM hx ha yid zid bal cut
  have bound := Hrect h shift g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let depth : ℝ := ((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ):ℝ)+1
  have dep : 0 ≤ depth := by dsimp only [depth];positivity
  have ml : depth ≤ L*M^ν := logs.1
  have gl : 2+max 0 (Real.log (2/τ)) ≤ G*M^ν := by
    rcases le_total 0 (Real.log (2/τ)) with e|e
    · rw [max_eq_right e]; exact logs.2
    · rw [max_eq_left e,add_zero]
      have a : 2 ≤ G := le_add_of_nonneg_right (by positivity)
      exact a.trans (le_mul_of_one_le_right Gpos (Real.one_le_rpow hm1 hν.le))
  have mulb := mul_le_mul_of_nonneg_left cost (show 0 ≤ 2*depth by positivity)
  have fin := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (show 2*depth ≤ 2*(L*M^ν) by linarith only [ml])
    (le_refl (8*C*D*J)) (by dsimp only [J];positivity) (by positivity)) gl lc (by dsimp only [J];positivity)) (le_refl w) wpos (by dsimp only [J];positivity)) sc' (by positivity) (by dsimp only [J];positivity)
  calc
    _ ≤ 2*depth*(profile_sparseRectangleCost C D R w z τ Q K d ε * _ * _) := bound.trans_eq (by dsimp only [depth,R,w,z,τ,Q,d,A];ring)
    _ ≤ _ := mulb
    _ = 2*depth*(8*C*D*J)*(2+max 0 (Real.log (2/τ)))*w*(F*(R*Y/√(8*z)*√(K/H))) := by dsimp only [F,Y]; ring
    _ ≤ _ := fin
    _ = _ := by
      have id : M^(5*ν/2+14*ε) = M^ν*M^(14*ε)*M^ν*M^(ν/2) := by
        rw [←Real.rpow_add hm0,←Real.rpow_add hm0,←Real.rpow_add hm0];congr 1;ring
      rw [id];dsimp only [J];ring

end UniformDivisor.Spectral
end
end

/-! ## Profile Retained -/

section
/-!
Summing the frequency intervals, the radial grids, and the divisors of h.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 050 and 058–064
(Apache-2.0). The spectral estimates here use constants independent of h.
-/

noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Arithmetic DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed hiding windowBudget
open Filter Classical
open scoped Topology ContDiff

set_option maxHeartbeats 1300000 in
theorem profile_uniform_integrated_cell_power (hmass : HybridMass) {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (Δ H K : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → profile M h * M^(2*ν) ≤ Δ → 1/2 ≤ H → 1/2 ≤ K →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤
      C*profile M h*M^(5*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := profile_uniform_retained_cell_power hmass hn hn' he he'
  refine ⟨C,hC,?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ)] with M bound hm
  intro h shift g i j Δ H K hg hs hΔ hH hK W hW f U B hu hb hv hz
  have mpos := zero_lt_one.trans_le hm
  have ab : M/2 ≤ 4*M := by linarith
  have vi : IntervalIntegrable (windowBudget W) volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0<x)))).intervalIntegrable_of_Icc ab
  obtain ⟨bi,eq⟩ := integrated_retained_cell W hW h g i j (Nat.pos_of_mem_divisors hg) mpos Δ (M^ν) f U B
  rw [←eq]
  change _ ≤ _ * ∫ x in (M/2)..(4*M),windowBudget W x
  rw [←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm ab).trans
  apply intervalIntegral.integral_mono_on ab bi.norm (vi.const_mul _)
  intro x hx
  by_cases ex : ∃ u∈U,∃ b∈B,retainedMode M Δ (M^ν) g (i,j) (orientedK f u) (orientedL f b)
  · obtain ⟨u,uu,b,bb,ret⟩ := ex
    have Hp : 0 < H := by linarith
    have Kp : 0 < K := by linarith
    have uk : |((orientedK f u:ℤ):ℝ)| = (u:ℝ) := by cases f <;> simp [orientedK]
    have bl : |((orientedL f b:ℤ):ℝ)| = (b:ℝ) := by cases f <;> simp [orientedL]
    apply bound h shift g i j (orientedK f u) (orientedL f b) Δ H K x hg hs hΔ hx hH hK _ _ _ _ ret W
      (hW.of_le (by norm_num)) U B f hu hb hv hz
    · rw [uk];linarith [(le_div_iff₀ Hp).mp (hv u uu).1]
    · rw [uk];linarith [(div_le_iff₀ Hp).mp (hv u uu).2]
    · rw [bl];linarith [(le_div_iff₀ Kp).mp (hz b bb).1]
    · rw [bl];linarith [(div_le_iff₀ Kp).mp (hz b bb).2]
  · have zero : maskedArithmeticRectangle W h g i j M Δ (M^ν) x f U B = 0 :=
      Finset.sum_eq_zero fun u uu => Finset.sum_eq_zero fun b bb => ite_eq_right (fun hp => ex ⟨u,uu,b,bb,hp⟩)
    have xpos : 0 < x := by linarith [hx.1]
    have hbudget : 0 < profile M h := one_pos.trans_le (profile_ge (by linarith))
    rw [zero,norm_zero];dsimp only [windowBudget];positivity

set_option maxHeartbeats 1300000 in
theorem profile_uniform_signed_box_power (hmass : HybridMass) {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (g i j : ℕ) (Δ : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → profile M h * M^(2*ν) ≤ Δ →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ),
    U ⊆ Finset.Icc 1 ⌊M^6⌋₊ → B ⊆ Finset.Icc 1 ⌊M^6⌋₊ →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤ D*profile M h*M^(9*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := profile_uniform_integrated_cell_power hmass hn hn' he he'
  obtain ⟨L,hL,lb⟩ := band_labels_bound hn
  refine ⟨L^2*C,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (3:ℝ)] with M bound hm
  intro h shift g i j Δ hg hs hΔ W hW f U B hu hb
  let N := ⌊M^6⌋₊
  let S := bandLabels N
  let q := 5*ν/2+14*ε
  let E := C*profile M h*M^q*cutoffVariation W M
  have hm0 : 0 < M := by linarith
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hbudget : 0 < profile M h := one_pos.trans_le (profile_ge (by linarith))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hp {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :=
    (Finset.mem_Icc.mp (sub (Finset.mem_filter.mp uu).1)).1
  have b1 (a : ℕ × Bool) : 1/2 ≤ bandScale a := by
    have v : (1:ℝ) ≤ 2^a.1 := one_le_pow₀ (by norm_num)
    unfold bandScale;split <;> linarith
  have rat {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :
      (u:ℝ)/bandScale a ∈ Icc (1:ℝ) (3/2) := by
    rw [←(Finset.mem_filter.mp uu).2];exact (subBand_ratio (hp sub a u uu)).2
  have cell (a c : ℕ × Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (bandFiber U a) (bandFiber B c)‖ ≤ E :=
    bound h shift g i j Δ (bandScale a) (bandScale c) hg hs hΔ (b1 a) (b1 c) W hW f _ _ (hp hu a) (hp hb c) (rat hu a) (rat hb c)
  rw [weighted_band_partition W h g i j M Δ (M^ν) f U B N (fun u uu => (Finset.mem_Icc.mp (hu uu)).2) (fun b bb => (Finset.mem_Icc.mp (hb bb)).2)]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => cell a c))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc := lb M hm
  have pow := mul_le_mul hc hc (Nat.cast_nonneg _) (mul_nonneg hL (Real.rpow_nonneg hm0.le _))
  calc _ = ((bandLabels N).card:ℝ)*(bandLabels N).card*E := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right pow hE
       _ = _ := by
         have id : M^(9*ν/2+14*ε) = M^ν*M^ν*M^q := by
           rw [←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
         rw [id];dsimp only [E];ring

set_option maxHeartbeats 1300000 in
theorem profile_uniform_global_retained_power (hmass : HybridMass) {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ h : ℕ, (h:ℝ) ≤ M^2 → ∀ (Δ η : ℝ), profile M h * M^(2*ν) ≤ Δ → η ≤ 1 →
      ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W →
      ‖modePortion W h M Δ η (retainedMode M Δ (M^ν))‖ ≤ C*(h.divisors.card:ℝ)*profile M h*M^(13*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨D,hD,main⟩ := profile_uniform_signed_box_power hmass hn hn' he he'
  obtain ⟨K,hK,grid⟩ := radial_grid_log_budget hn
  refine ⟨8*K*D,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (1600:ℝ)] with M Hbox hm
  intro h shift Δ η hΔ hη W hW
  let N := ⌊M^6⌋₊
  let q := 9*ν/2+14*ε
  let E := D*profile M h*M^q*cutoffVariation W M
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hh : (h:ℝ) ≤ M^2 := shift
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans (profile_width hm1 hn hΔ)
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hbudget : 0 < profile M h := one_pos.trans_le (profile_ge (by linarith))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  let Z (g : ℕ) (s : ℕ × ℕ) := ∑ k∈boxFrequencies (gridCutoff M Δ η g s),(2*(Real.pi:ℂ)*I*k)⁻¹*
    ∑ l∈(Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋) ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter
      (retainedMode M Δ (M^ν) g s k),frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have gs (g : ℕ) (hg : g∈h.divisors) (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) : ‖Z g s‖ ≤ 2*E := by
    obtain ⟨i,j⟩ := s
    let S := boxFrequencies (gridCutoff M Δ η g (i,j))
    have eq : Z g (i,j) = _ := wide_signed_rows W h g i j (T:=M^ν) hm hh hg hs Δ1 hη
    have bp (f : Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (signedRows S N f) (Finset.Icc 1 N)‖ ≤ E :=
      Hbox h shift g i j Δ hg hs hΔ W hW f _ _ (Finset.filter_subset ..) (Finset.Subset.rfl)
    rw [eq];exact (norm_add_le ..).trans ((add_le_add (bp false) (bp true)).trans_eq (by ring))
  have gsum (g : ℕ) (hg : g∈h.divisors) : ‖∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ K*(M^ν)^2*(2*E) := by
    let n := weilDivisorLimit M h g
    have nM : (n:ℝ) ≤ 20*M := (wide_limit hm1 hh (Nat.pos_of_mem_divisors hg)).trans (by linarith)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (gs g hg)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (grid n M hm1 nM) (by positivity)
  change ‖(4:ℂ)*∑ g∈h.divisors,∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum gsum)) (by norm_num : (0:ℝ)≤4)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have id : M^(13*ν/2+14*ε) = (M^ν)^2*M^q := by
    rw [sq,←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
  rw [id];dsimp only [E];exact le_of_eq (by ring)

end UniformDivisor.Spectral
end
end
