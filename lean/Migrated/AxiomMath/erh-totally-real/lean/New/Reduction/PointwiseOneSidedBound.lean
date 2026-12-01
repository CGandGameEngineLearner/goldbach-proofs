import New.Reduction.OneSidedBound

/-!
# Pointwise analytic tail from selected determinant data

Extract the existing integer-to-real argument without requiring odd-class estimates
at unrelated parameters. All arithmetic premises remain explicit.
-/

open DirichletCharacter Filter Finset Real ZMod

namespace New

/-- A subpower remainder estimate at the integers for this fixed parameter suffices
for the real-variable power-saving bound. -/
theorem eventually_primeRemainderRay_le_rpow_of_nat_subpower
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_nat_subpower : ∀ᶠ x : ℕ in atTop,
      primeRemainderRay k P.quadChar P.q₀ x ≤
        (64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
          2 * Module.finrank ℚ k + 1) *
          exp (36 * Real.sqrt (100 * P.q₀ * P.d + 2) *
            Real.sqrt (Real.log x * Real.log (Real.log x))) *
          (x : ℝ) ^ (-1 / 2 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1 / 2 + ε) := by
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 4 ∧ 2 * δ ≤ ε := by
    refine ⟨min (1 / 8) (ε / 2), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 8) (ε / 2)]
    · linarith [min_le_right (1 / 8) (ε / 2)]
  set C : ℝ := 64 * Module.finrank ℚ k * Module.finrank (abelianSubfield k) k * P.q₀.totient +
    2 * Module.finrank ℚ k + 1
  set D_lip : ℝ := 4 * Real.log 2 * Module.finrank ℚ k - (cycloRelDeg k P.q₀ : ℝ)⁻¹
  have hD_lip_nn : 0 ≤ D_lip := by
    have h_inv : (cycloRelDeg k P.q₀ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k P.q₀)
    have h_deg : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
    have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [log_two_gt_d9]
    dsimp only [D_lip]; nlinarith
  set t : ℝ := -1 / 2 + δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have hη_le (v : FinPlace k) : ‖P.quadChar v.asIdeal‖ ≤ 1 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).2
  let c_sub : ℝ := 36 * Real.sqrt (100 * P.q₀ * P.d + 2)
  have hc_sub_pos : 0 < c_sub := by positivity
  have h_log : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_loglog : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h_log
  have h_sub_le_rpow : ∀ᶠ x : ℕ in atTop,
      exp (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) ≤ (x : ℝ) ^ δ := by
    set K : ℝ := (c_sub / δ) ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    have ho := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).const_mul_left K
    filter_upwards [h_log.eventually ho.eventuallyLE, h_log.eventually_ge_atTop 1,
      h_loglog.eventually_ge_atTop 0, eventually_ge_atTop 1] with x hx hy1 hL0 hx1
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
    have hy_pos : 0 < Real.log (x : ℝ) := by linarith
    have h1 : K * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
      have h1' : ‖K * (Real.log (Real.log (x : ℝ))) ^ (1 : ℝ)‖ ≤ ‖(Real.log (x : ℝ)) ^ (1 : ℝ)‖ := hx
      rw [rpow_one, rpow_one, Real.norm_of_nonneg (mul_nonneg hK_pos.le hL0),
        Real.norm_of_nonneg (zero_le_one.trans hy1)] at h1'
      exact h1'
    have h_sq : (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) ^ 2 ≤ (δ * Real.log x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hy_pos.le hL0), mul_pow]
      have hK_ge : (c_sub / δ) ^ 2 ≤ K := by dsimp only [K]; linarith
      have h2 : c_sub ^ 2 * Real.log (Real.log (x : ℝ)) ≤ δ ^ 2 * Real.log (x : ℝ) := by
        have h3 : (c_sub / δ) ^ 2 * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
          (mul_le_mul_of_nonneg_right hK_ge hL0).trans h1
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hδ)] at h3
        linarith
      nlinarith
    have h_lin : c_sub * Real.sqrt (Real.log x * Real.log (Real.log x)) ≤ δ * Real.log x :=
      le_of_sq_le_sq h_sq (mul_nonneg hδ.le hy_pos.le)
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
    exact exp_le_exp.2 h_lin
  have h_nat : ∀ᶠ x : ℕ in atTop, primeRemainderRay k P.quadChar P.q₀ x ≤ C * (x : ℝ) ^ t := by
    filter_upwards [h_nat_subpower,
      h_sub_le_rpow, eventually_ge_atTop 1] with x hx hsub hx1
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    calc primeRemainderRay k P.quadChar P.q₀ x
        ≤ C * exp (c_sub * Real.sqrt (Real.log x * Real.log (Real.log x))) *
            (x : ℝ) ^ (-1 / 2 : ℝ) := by simpa only [C, c_sub, mul_assoc] using hx
      _ ≤ C * (x : ℝ) ^ δ * (x : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
      _ = C * ((x : ℝ) ^ (-1 / 2 : ℝ) * (x : ℝ) ^ δ) := by ring
      _ = C * (x : ℝ) ^ t := by rw [← rpow_add hx_pos, ht]
  have h_floor : ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually h_nat
  have h_large : ∀ᶠ y : ℝ in atTop, 2 * C + D_lip ≤ y ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * C + D_lip)
  filter_upwards [h_floor, h_large, eventually_ge_atTop 2] with y hy_floor hy_large hy
  have hy_one : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := one_pos.trans_le hy_one
  calc primeRemainderRay k P.quadChar P.q₀ y
      ≤ primeRemainderRay k P.quadChar P.q₀ ⌊y⌋₊ + D_lip / y :=
        sub_le_iff_le_add'.1 (primeRemainderRay_sub_primeRemainderRay_floor_le hη_le hy_one)
    _ ≤ C * (⌊y⌋₊ : ℝ) ^ t + D_lip * y ^ (-1 : ℝ) := by grw [hy_floor, rpow_neg_one, div_eq_mul_inv]
    _ ≤ C * (2 * y ^ t) + D_lip * y ^ t := by
        gcongr
        exact natFloor_rpow_le_two_mul_rpow hy ht_ge ht_le
    _ = (2 * C + D_lip) * y ^ t := by ring
    _ ≤ y ^ δ * y ^ t := by gcongr
    _ = y ^ (δ + t) := (rpow_add hy_pos δ t).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_le_rpow_of_exponent_le hy_one (by linarith)


/-- The selected principal-ray determinant input yields the real-variable tail
at this fixed parameter; no all-parameter odd-class input is required here. -/
theorem eventually_primeRemainderRay_le_rpow_of_principal_ray_selected {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (S : ∀ Q : Parameters k, Q.SourceProfile) (B : Type) [Field B] [NumberField B] [Algebra P.F B]
    [IsGalois ℚ B] [Algebra B Ω]
    (h_div : P.HasStandardDataDivisibility (S P))
    (h_vac : P.HasIntegralVacuum) (h_lw : ERH.LowerWitness S)
    (h_selected : ∃ C : ℕ, ∀ (D : Data P), D.src = S P →
      PrincipalRayPairSpec P B D.towerExp D.logB (D.levelPrime 0) (D.levelPrime 1) D.piMBar →
      (C : ℝ) ≤ D.logX →
      ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile ∧
        ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1 / 2 + ε) :=
  eventually_primeRemainderRay_le_rpow_of_nat_subpower P
    (eventually_primeRemainderRay_natCast_le_of_principal_ray_selected
      P S B h_div h_vac h_lw h_selected) hε

end New
