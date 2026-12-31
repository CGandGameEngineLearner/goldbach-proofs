import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.ShiftRanges
-- SPDX-License-Identifier: Apache-2.0

/-! Pass from the spectral columns to a dyadic bound, then sum the
dyadic discrepancies and restore the finite Ramanujan series. -/

/-! ## Spectral Power -/

section
/-! The level-one spectral input, the dyadic estimate, and the two sharp estimates. -/
noncomputable section
namespace UniformDivisor
open Real Set Filter Spectral

theorem inner_residual (hmass : MaassPower) (hhol : HolPower) {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℝ in atTop, ∀ (f : ℕ) (Δ : ℝ),
    1 ≤ f → InnerRange M f → profile M f*M^(2*ν) ≤ Δ → Δ ≤ M →
    ‖residual f M Δ‖ ≤ K*profile M f*M^(24*ν) := by
  obtain ⟨A,hA,a⟩ := split_modes hn
  obtain ⟨C,hC,c⟩ := inner_low hmass hhol hn (by linarith)
  obtain ⟨D,hD,d⟩ := profile_high_bound (hybrid_of_power hmass) hn hn'
  obtain ⟨G,hG,g⟩ := tau_bound hn
  refine ⟨1+(A+C+D)*G,by positivity,?_⟩
  filter_upwards [d,eventually_ge_atTop (400:ℝ)] with M H hbase
  have hm : 1 ≤ M := by linarith
  intro f Δ hf hr hd hu'
  have hu := hr.upper hm
  have hm0 := one_pos.trans_le hm
  have hb : 1 ≤ profile M f := profile_ge hm
  have hb0 := one_pos.trans_le hb
  have hd1 := (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans (profile_width hm hn hd)
  have hτ := (g f hf).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hn.le) hG.le)
  rw [←Real.rpow_natCast_mul hm0.le,Nat.cast_ofNat] at hτ
  let Z := f.divisors.card * profile M f * M^(22*ν)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hZ' : Z ≤ G*profile M f*M^(24*ν) := by
    have id : M^(24*ν) = M^(2*ν) * M^(22*ν) := by rw [←Real.rpow_add hm0];congr 1;ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hb0.le)
      (Real.rpow_nonneg hm0.le (22*ν))).trans_eq (by rw [id];ring)
  have s : ‖residual f M Δ - (low f M Δ ν + high f M Δ ν)‖ ≤ A*Z := by
    apply (a f M Δ hu hd1 hu').trans
    have p : (f.divisors.card:ℝ) ≤ Z :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hb).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm (by positivity)))
    exact mul_le_mul_of_nonneg_left p hA
  have l : ‖low f M Δ ν‖ ≤ C*Z := (c hbase hr hu hd1 hu').trans_eq (by unfold Z;ring)
  have u : M^(21*ν) ≤ M^(22*ν) := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  have t : ‖high f M Δ ν‖ ≤ D*Z := (H f Δ hu hd hu').trans (by unfold Z;rw [show D*(↑f.divisors.card * profile M f * M^(22*ν)) = D*↑f.divisors.card*profile M f*M^(22*ν) by ring];gcongr)
  have r := (norm_le_norm_sub_add (residual f M Δ) (low f M Δ ν + high f M Δ ν)).trans
    (add_le_add s ((norm_add_le ..).trans (add_le_add l t)))
  exact r.trans (by linarith only [mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ A+C+D),
                      show 0 ≤ profile M f*M^(24*ν) by positivity])


theorem core_one {M f : ℝ} (hm : 1 ≤ M) (hf : 0 ≤ f) :
    1 ≤ core M f := (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans (core_ge hm hf)

theorem core_width {ν M Δ : ℝ} {f : ℕ} (hm : 1 ≤ M) (hn : 0 < ν)
    (hd : core M f * M^(2*ν) ≤ Δ) : M^(2/3:ℝ) ≤ Δ :=
  (core_ge hm (Nat.cast_nonneg _)).trans ((le_mul_of_one_le_right
    (zero_le_one.trans (core_one hm (Nat.cast_nonneg _))) (Real.one_le_rpow hm (by positivity))).trans hd)

theorem spectral_residual (hmass : MaassPower) (hhol : HolPower)
    {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℝ in atTop, ∀ (f : ℕ) (Δ : ℝ),
    1 ≤ f → (f:ℝ) ≤ M^2 → core M f*M^(2*ν) ≤ Δ → Δ ≤ M →
    ‖residual f M Δ‖ ≤ K*core M f*M^(24*ν) := by
  obtain ⟨C,hC,c⟩ := residual_bound hn hn'
  obtain ⟨D,hD,d⟩ := inner_residual hmass hhol hn hn'
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [c,d,eventually_ge_atTop (1:ℝ)] with M c d h
  intro f Δ hf hu hd hΔ
  have hp := one_pos.trans_le h
  have hf0 := Nat.cast_nonneg (α:=ℝ) f
  have hb := one_pos.trans_le (core_one h hf0)
  have hC' := hC.trans_le (le_max_left C D)
  by_cases ho : (f:ℝ) ≤ M^(2/3:ℝ)
  · have e : budget M f ≤ core M f := by
      rw [budget_two_thirds hp hf0 ho]
      exact core_ge h hf0
    have z := c f Δ hf hu ((mul_le_mul_of_nonneg_right e (by positivity)).trans hd) hΔ
    have hB := one_pos.trans_le (budget_ge (f:=f) h)
    exact z.trans (mul_le_mul (mul_le_mul (le_max_left ..) e hB.le hC'.le)
      (Real.rpow_le_rpow_of_exponent_le h (by linarith)) (by positivity) (by positivity))
  · have hr : InnerRange M f := ⟨(not_le.mp ho).le,by simpa using hu⟩
    rw [←profile_core] at hd ⊢
    have hB := one_pos.trans_le (profile_ge (f:=f) h)
    apply (d f Δ hf hr hd hΔ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hB.le) (Real.rpow_nonneg hp.le _)

theorem spectral_dyadic (hmass : MaassPower) (hhol : HolPower) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℝ in atTop, ∀ (f : ℕ), 1 ≤ f → (f:ℝ) ≤ M^2 →
      |discrepancy f (2*M)-discrepancy f M| ≤ K*core M f*M^δ := by
  let ν := min (1/300:ℝ) (δ/24)
  have hn : 0 < ν := lt_min (by norm_num) (by positivity)
  have hn1 : ν ≤ 1/300 := min_le_left ..
  have hn2 : ν ≤ δ/24 := min_le_right ..
  obtain ⟨K,hK,H⟩ := spectral_residual hmass hhol hn hn1
  obtain ⟨E,hE,e⟩ := dyadic_inequality hn
  obtain ⟨A,hA,a⟩ := discrepancy_trivial hn
  refine ⟨K+2*E+3*A,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (4:ℝ)] with M H hm
  intro f hf hu
  have hm1 : 1 ≤ M := by linarith
  have hm0 := one_pos.trans_le hm1
  have hh3 := hu.trans (pow_le_pow_right₀ hm1 (by decide : 2 ≤ 3))
  have b : 0 < core M f := one_pos.trans_le (core_one hm1 (Nat.cast_nonneg _))
  let Δ := core M f * M^(2*ν)
  have hd0 : M^(2/3:ℝ) ≤ Δ := core_width hm1 hn le_rfl
  have hd1 : 1 ≤ Δ := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ) ≤ 2/3)).trans hd0
  have pow : Δ*M^ν ≤ core M f*M^δ := by
    unfold Δ
    rw [mul_assoc,← Real.rpow_add hm0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) b.le
  rcases le_total Δ M with hd2|hd2
  · have s := H f Δ hf hu le_rfl hd2
    have s' := s.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
      (by linarith : 24*ν ≤ δ)) (by positivity))
    have edge : E*(Δ+M^(2/3:ℝ))*M^ν ≤ 2*E*(core M f*M^δ) := by
      calc
        _ ≤ E*(Δ+Δ)*M^ν := by gcongr
        _ = 2*E*(Δ*M^ν) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)
    apply (e hm hf hh3 hd1 hd2).trans
    exact (add_le_add s' edge).trans (by linarith only [show 0 ≤ A*core M f*M^δ by positivity])
  · have d := (mul_le_mul_of_nonneg_right hd2 (Real.rpow_nonneg hm0.le ν)).trans pow
    have d1 := a hm1 hf hh3 (x:=2*M) ⟨by linarith,by linarith⟩
    have d2 := a hm1 hf hh3 (x:=M) ⟨hm1,by linarith⟩
    exact (abs_sub ..).trans ((add_le_add d1 d2).trans (by
      linarith only [mul_le_mul_of_nonneg_left d hA.le,
        show 0 ≤ (K+2*E)*core M f*M^δ by positivity]))


/-- A uniform bound on the full square range, including the endpoint. -/
theorem spectral_square (hmass : MaassPower) (hhol : HolPower) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X f : ℕ, 2 ≤ X → 1 ≤ f → (f:ℝ) ≤ (X:ℝ)^2 →
      |shifted X f - mainTerm eulerMascheroniConstant X f| ≤ C*(core X f * (X:ℝ)^δ) := by
  obtain ⟨K,hK,H⟩ := spectral_dyadic hmass hhol hd
  obtain ⟨L,hL⟩ := eventually_atTop.mp H
  obtain ⟨C,hC,T⟩ := transfer hd hK (le_max_left 1 L)
  refine ⟨C,hC,?_⟩
  intro X f hX hf hu
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hf0 := Nat.cast_nonneg (α:=ℝ) f
  rw [←mul_assoc]
  apply T X f _ hX hf hu (core_one hx hf0)
  intro M hl hb hm
  have hm1 := (le_max_left ..).trans hl
  have hp := one_pos.trans_le hm1
  have hmx := core_mono hm1 hm hf0
  have hr := core_sq hm1 hf0 (hmx.trans hb)
  have s := hL M ((le_max_right ..).trans hl) f hf hr
  exact s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx hK.le) (by positivity))

end UniformDivisor
end
end
