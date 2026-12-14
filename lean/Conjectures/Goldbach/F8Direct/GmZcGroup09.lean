import Conjectures.Goldbach.F8Direct.GmZcGroup08

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace GammaRatioAllT

private lemma eventually_mul_exp_le_exp_exp (C A : ℝ) (hC : 0 ≤ C) (_hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ C * Real.exp (A * t) ≤ Real.exp (Real.exp t) := by
  let B : ℝ := max 0 (Real.log (C + 1))
  let M : ℝ := max 1 (4 * (B + A))
  filter_upwards [Filter.eventually_ge_atTop M] with t ht
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have ht_pos : 0 ≤ t := by linarith
  have hM : 4 * (B + A) ≤ t := (le_max_right 1 _).trans ht
  have hquad : B + A * t ≤ t ^ 2 / 2 := by
    have : B * 1 ≤ B * t := mul_le_mul_of_nonneg_left ht1 (le_max_left 0 _)
    nlinarith [sq_nonneg t]
  have hexp_t : t ^ 2 / 2 ≤ Real.exp t := by
    have hp := Real.pow_div_factorial_le_exp t ht_pos 2
    norm_num at hp
    exact hp
  refine ⟨ht1, ?_⟩
  by_cases hC0 : C = 0
  · simp [hC0, (Real.exp_pos _).le]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hlogC : C ≤ Real.exp B := by
      rw [← Real.log_le_iff_le_exp hCpos]
      exact (Real.log_le_log hCpos (by linarith)).trans (le_max_right _ _)
    calc C * Real.exp (A * t)
        ≤ Real.exp B * Real.exp (A * t) := by gcongr
      _ = Real.exp (B + A * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr hquad
      _ ≤ Real.exp (Real.exp t) := Real.exp_le_exp.mpr hexp_t

private lemma isBigO_strip_of_mul_exp {f : ℂ → ℂ} {a b M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| → ‖f z‖ ≤ M * Real.exp (A * |z.im|)) :
    f =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
      fun z : ℂ => Real.exp (1 * Real.exp (1 * |z.im|)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.eventually_inf_principal, Filter.eventually_comap]
  refine (eventually_mul_exp_le_exp_exp M A hM hA).mono fun t ⟨ht1, hexp_t⟩ z hzt hz_strip => ?_
  rw [Function.comp_apply] at hzt
  have him1 : 1 ≤ |z.im| := by rw [hzt]; exact ht1
  have hexp : M * Real.exp (A * |z.im|) ≤ Real.exp (Real.exp |z.im|) := by
    rw [hzt]; exact hexp_t
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (hf z hz_strip.1.le hz_strip.2.le him1).trans hexp

lemma LFunction_isBigO_strip {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.LFunction χ =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5))]
      fun z : ℂ => Real.exp (1 * Real.exp (1 * |z.im|)) := by
  classical
  obtain ⟨C₁, hC₁⟩ := norm_completedLFunction_strip_bounded χ (show -(1 / 5 : ℝ) ≤ 6 / 5 by norm_num)
  obtain ⟨C₂, A₂, hC₂, hA₂, hG⟩ := norm_Gammaℝ_inv_strip_le (σ₁ := -(1 / 5)) (σ₂ := 2 + 1 / 5)
    (by norm_num) (by norm_num)
  refine isBigO_strip_of_mul_exp (mul_nonneg (le_max_left 0 C₁) hC₂) hA₂ fun z hz1 hz2 him1 => ?_
  have hq1 : q ≠ 1 := by omega
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (.inr hq1), norm_div, div_eq_mul_inv,
    ← norm_inv]
  have hc1 := (hC₁ z hz1 hz2 him1).trans (le_max_right 0 C₁)
  have hg1 : ‖(DirichletCharacter.gammaFactor χ z)⁻¹‖ ≤ C₂ * Real.exp (A₂ * |z.im|) := by
    rw [DirichletCharacter.gammaFactor]
    split_ifs
    · exact hG z (by linarith) (by linarith) him1
    · have hg_add := hG (z + 1) (by simp; linarith) (by simp; linarith) (by simpa using him1)
      simpa using hg_add
  calc
    ‖DirichletCharacter.completedLFunction χ z‖ * ‖(DirichletCharacter.gammaFactor χ z)⁻¹‖
      ≤ max 0 C₁ * (C₂ * Real.exp (A₂ * |z.im|)) := by gcongr
    _ = max 0 C₁ * C₂ * Real.exp (A₂ * |z.im|) := (mul_assoc _ _ _).symm

lemma zetaMod_isBigO_strip :
    (fun z : ℂ => (z - 1) / (z + 2) * riemannZeta z) =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5))]
      fun z : ℂ => Real.exp (1 * Real.exp (1 * |z.im|)) := by
  let χ₁ : DirichletCharacter ℂ 1 := 1
  obtain ⟨C₁, hC₁⟩ := norm_completedLFunction_strip_bounded χ₁ (show -(1 / 5 : ℝ) ≤ 6 / 5 by norm_num)
  obtain ⟨C₂, A₂, hC₂, hA₂, hG⟩ := norm_Gammaℝ_inv_strip_le (σ₁ := -(1 / 5)) (σ₂ := 6 / 5)
    (by norm_num) (by norm_num)
  refine isBigO_strip_of_mul_exp (mul_nonneg (le_max_left 0 C₁) hC₂) hA₂ fun z hz1 hz2 him1 => ?_
  have hrat : ‖(z - 1) / (z + 2)‖ ≤ 1 := by
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    norm_num
    nlinarith
  have hz0 : z ≠ 0 := fun h => by rw [h] at him1; simp at him1; linarith
  have hz_eq : riemannZeta z = DirichletCharacter.completedLFunction χ₁ z / Complex.Gammaℝ z := by
    have h1 := DirichletCharacter.LFunction_modOne_eq (χ := χ₁)
    have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₁ z (.inl hz0)
    have hev : χ₁.Even := by simp [χ₁, DirichletCharacter.Even]
    rw [hev.gammaFactor_def] at h2
    simpa [h1] using h2
  have hmul : ‖DirichletCharacter.completedLFunction χ₁ z / Complex.Gammaℝ z‖ =
      ‖DirichletCharacter.completedLFunction χ₁ z‖ * ‖(Complex.Gammaℝ z)⁻¹‖ := by
    rw [norm_div, div_eq_mul_inv, ← norm_inv]
  rw [norm_mul, hz_eq, hmul]
  have hc1 := (hC₁ z hz1 hz2 him1).trans (le_max_right 0 C₁)
  have hg1 := hG z hz1 hz2 him1
  calc
    ‖(z - 1) / (z + 2)‖ * (‖DirichletCharacter.completedLFunction χ₁ z‖ * ‖(Complex.Gammaℝ z)⁻¹‖)
      ≤ 1 * (max 0 C₁ * (C₂ * Real.exp (A₂ * |z.im|))) := by gcongr
    _ = max 0 C₁ * C₂ * Real.exp (A₂ * |z.im|) := by rw [one_mul, ← mul_assoc]


end GammaRatioAllT
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace StripPhragmenLindelof
open GammaRatioAllT

set_option maxHeartbeats 800000 in
theorem strip_phragmen_lindelof {g : ℂ → ℂ} {a b M_R M_L Q : ℝ}
    (hab : a < b) (hwidth : b - a ≤ 2) (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hQ : 1 ≤ Q)
    (hfd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo a b))
    (hgrowth : g =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
      fun z : ℂ => Real.exp (1 * Real.exp (1 * |z.im|)))
    (hle_b : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ M_R)
    (hle_a : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ M_L * (Q * (|z.im| + 5) / (2 * Real.pi)) ^ ((b - a) / 2))
    {s₀ : ℂ} (hs_a : a ≤ s₀.re) (hs_b : s₀.re ≤ b) :
    ‖g s₀‖ ≤ Real.exp ((b - a) ^ 2 / 10) * max M_R M_L *
      (Q * (|s₀.im| + 5) / (2 * Real.pi)) ^ ((b - s₀.re) / 2) := by
  let P : ℝ := Q * (|s₀.im| + 5) / (2 * Real.pi)
  have hP : 0 < P := by positivity
  let δ : ℝ := 1 / 20
  let H : ℂ → ℂ := fun z =>
    g z * (P : ℂ) ^ ((z - (b : ℂ)) / 2) * Complex.exp ((δ : ℂ) * (z - s₀) ^ 2)
  have hpow_diff : Differentiable ℂ (fun z : ℂ => (P : ℂ) ^ ((z - (b : ℂ)) / 2)) := by
    intro z
    refine DifferentiableAt.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr hP.ne'))
    exact (differentiableAt_id.sub (differentiableAt_const _)).div_const 2
  have hexp_diff : Differentiable ℂ (fun z : ℂ => Complex.exp ((δ : ℂ) * (z - s₀) ^ 2)) :=
    ((differentiable_id.sub (differentiable_const _)).pow 2 |>.const_mul _).cexp
  have hH_fd : DiffContOnCl ℂ H (Complex.re ⁻¹' Set.Ioo a b) :=
    ⟨(hfd.differentiableOn.mul hpow_diff.differentiableOn).mul hexp_diff.differentiableOn,
      (hfd.continuousOn.mul hpow_diff.continuous.continuousOn).mul
        hexp_diff.continuous.continuousOn⟩
  have hpow_norm : ∀ z : ℂ, ‖(P : ℂ) ^ ((z - (b : ℂ)) / 2)‖ = P ^ ((z.re - b) / 2) := by
    intro z
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hP]
    simp [Complex.div_ofNat_re]
  have hexp_norm : ∀ z : ℂ, ‖Complex.exp ((δ : ℂ) * (z - s₀) ^ 2)‖ =
      Real.exp (δ * ((z.re - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  have hgrowth_H : ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      H =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
        fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    have hc : (1 : ℝ) < Real.pi / (b - a) := by
      rw [lt_div_iff₀ (sub_pos.mpr hab)]
      linarith [Real.pi_gt_three]
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := hgrowth.exists_pos
    let P_strip : ℝ := max (P ^ ((a - b) / 2)) (P ^ ((b - b) / 2))
    let C_bd : ℝ := C₀ * P_strip * Real.exp (δ * (b - a) ^ 2)
    have hP_strip_nonneg : 0 ≤ P_strip := le_max_of_le_left (Real.rpow_nonneg hP.le _)
    refine ⟨1, hc, 1, Asymptotics.IsBigO.of_bound (max 1 C_bd) ?_⟩
    have hstrip : ∀ᶠ z in 𝓟 (Complex.re ⁻¹' Set.Ioo a b), a ≤ z.re ∧ z.re ≤ b :=
      Filter.eventually_principal.mpr fun z hz => ⟨hz.1.le, hz.2.le⟩
    refine (hC₀.and (hstrip.filter_mono inf_le_right)).mono fun z ⟨hgz, hz1, hz2⟩ => ?_
    have hP_le : ‖(P : ℂ) ^ ((z - (b : ℂ)) / 2)‖ ≤ P_strip := by
      rw [hpow_norm]
      by_cases hP1 : 1 ≤ P
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith))
      · push Not at hP1
        exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hP hP1.le (by linarith))
    have hE_le : ‖Complex.exp ((δ : ℂ) * (z - s₀) ^ 2)‖ ≤ Real.exp (δ * (b - a) ^ 2) := by
      rw [hexp_norm]
      apply Real.exp_le_exp.mpr
      have hre_sq : (z.re - s₀.re) ^ 2 ≤ (b - a) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (sub_pos.mpr hab).le, abs_le]
        constructor <;> linarith
      dsimp [δ]
      nlinarith [sq_nonneg (z.im - s₀.im)]
    have hgn : ‖g z‖ ≤ C₀ * Real.exp (1 * Real.exp (1 * |z.im|)) := by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hgz
    have hH_norm : ‖H z‖ ≤ C_bd * Real.exp (1 * Real.exp (1 * |z.im|)) := by
      dsimp [H]
      rw [norm_mul, norm_mul]
      calc ‖g z‖ * ‖(P : ℂ) ^ ((z - (b : ℂ)) / 2)‖ * ‖Complex.exp ((δ : ℂ) * (z - s₀) ^ 2)‖
          ≤ (C₀ * Real.exp (1 * Real.exp (1 * |z.im|))) * P_strip * Real.exp (δ * (b - a) ^ 2) :=
            mul_le_mul (mul_le_mul hgn hP_le (norm_nonneg _) (by positivity)) hE_le
              (norm_nonneg _) (by positivity)
        _ = C_bd * Real.exp (1 * Real.exp (1 * |z.im|)) := by ring
    refine hH_norm.trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 C_bd) (Real.exp_pos _).le
  let C_max : ℝ := Real.exp ((b - a) ^ 2 / 10) * max M_R M_L
  have hC_max : 0 ≤ C_max := by positivity
  have hle_b_H : ∀ z : ℂ, z.re = b → ‖H z‖ ≤ C_max := by
    intro z hzb
    dsimp [H]
    rw [norm_mul, norm_mul, hpow_norm, hexp_norm, hzb, sub_self, zero_div, Real.rpow_zero, mul_one]
    have hre_sq : (b - s₀.re) ^ 2 ≤ (b - a) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (sub_pos.mpr hab).le, abs_of_nonneg (by linarith)]
      linarith
    have hexp_le : Real.exp (δ * ((b - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) ≤
        Real.exp ((b - a) ^ 2 / 10) := by
      apply Real.exp_le_exp.mpr
      have hsub : (b - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2 ≤ (b - a) ^ 2 := by
        linarith [sq_nonneg (z.im - s₀.im)]
      have : δ * ((b - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2) ≤ (b - a) ^ 2 / 20 := by
        dsimp [δ]; linarith
      linarith [sq_nonneg (b - a)]
    calc ‖g z‖ * Real.exp (δ * ((b - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2))
        ≤ M_R * Real.exp ((b - a) ^ 2 / 10) := mul_le_mul (hle_b z hzb) hexp_le (by positivity) hMR
      _ ≤ max M_R M_L * Real.exp ((b - a) ^ 2 / 10) := by gcongr; exact le_max_left _ _
      _ = C_max := by ring
  have hle_a_H : ∀ z : ℂ, z.re = a → ‖H z‖ ≤ C_max := by
    intro z hza
    dsimp [H]
    rw [norm_mul, norm_mul, hpow_norm, hexp_norm, hza]
    let α : ℝ := (b - a) / 2
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have hP_cancel : (Q * (|z.im| + 5) / (2 * Real.pi)) ^ α * P ^ ((a - b) / 2) =
        ((|z.im| + 5) / (|s₀.im| + 5)) ^ α := by
      have hQpos : 0 < Q / (2 * Real.pi) := by positivity
      have h1 : Q * (|z.im| + 5) / (2 * Real.pi) = (Q / (2 * Real.pi)) * (|z.im| + 5) := by ring
      have h2 : P = (Q / (2 * Real.pi)) * (|s₀.im| + 5) := by dsimp [P]; ring
      rw [h1, Real.mul_rpow hQpos.le (by positivity), h2,
        show (a - b) / 2 = -α by dsimp [α]; ring,
        Real.rpow_neg (by positivity), Real.mul_rpow hQpos.le (by positivity)]
      have h_ne : (Q / (2 * Real.pi)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hQpos α).ne'
      have hs_pos : 0 ≤ |s₀.im| + 5 := by positivity
      have hz_pos : 0 ≤ |z.im| + 5 := by positivity
      have hden_ne : (|s₀.im| + 5) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
      rw [Real.div_rpow hz_pos hs_pos]
      field_simp [h_ne, hden_ne]
    let u : ℝ := |z.im - s₀.im|
    have hratio : (|z.im| + 5) / (|s₀.im| + 5) ≤ 1 + u / 5 := by
      have htri : |z.im| ≤ |s₀.im| + u := by
        have h0 := abs_add_le s₀.im (z.im - s₀.im)
        simpa [u, abs_sub_comm] using h0
      have hden : 5 ≤ |s₀.im| + 5 := by linarith [abs_nonneg s₀.im]
      rw [div_le_iff₀ (by positivity)]
      calc |z.im| + 5 ≤ (|s₀.im| + 5) + u := by linarith
        _ = 1 * (|s₀.im| + 5) + u * (5 / 5) := by ring
        _ ≤ 1 * (|s₀.im| + 5) + u * ((|s₀.im| + 5) / 5) := by gcongr
        _ = (1 + u / 5) * (|s₀.im| + 5) := by ring
    have hrpow_exp : ((|z.im| + 5) / (|s₀.im| + 5)) ^ α ≤ Real.exp (α * u / 5) := by
      have h1u : (|z.im| + 5) / (|s₀.im| + 5) ≤ Real.exp (u / 5) :=
        hratio.trans (by linarith [Real.add_one_le_exp (u / 5)])
      have h1 : ((|z.im| + 5) / (|s₀.im| + 5)) ^ α ≤ (Real.exp (u / 5)) ^ α :=
        Real.rpow_le_rpow (by positivity) h1u hα0
      refine h1.trans_eq ?_
      rw [← Real.exp_mul]
      congr 1; ring
    have hu_sq : u ^ 2 = (z.im - s₀.im) ^ 2 := sq_abs _
    have hre_sq : (a - s₀.re) ^ 2 ≤ (b - a) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (sub_pos.mpr hab).le, abs_le]
      constructor <;> linarith
    have hquad : α * u / 5 + δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2) ≤ (b - a) ^ 2 / 10 := by
      dsimp [α, δ]
      rw [← hu_sq]
      have hsq1 : 0 ≤ (u - (b - a)) ^ 2 := sq_nonneg _
      nlinarith
    calc ‖g z‖ * P ^ ((a - b) / 2) * Real.exp (δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2))
        ≤ (M_L * (Q * (|z.im| + 5) / (2 * Real.pi)) ^ α) * P ^ ((a - b) / 2) *
            Real.exp (δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by
          gcongr
          exact hle_a z hza
      _ = M_L * ((Q * (|z.im| + 5) / (2 * Real.pi)) ^ α * P ^ ((a - b) / 2)) *
            Real.exp (δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by ring
      _ = M_L * ((|z.im| + 5) / (|s₀.im| + 5)) ^ α *
            Real.exp (δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by rw [hP_cancel]
      _ ≤ M_L * Real.exp (α * u / 5) *
            Real.exp (δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by gcongr
      _ = M_L * Real.exp (α * u / 5 + δ * ((a - s₀.re) ^ 2 - (z.im - s₀.im) ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ M_L * Real.exp ((b - a) ^ 2 / 10) := by gcongr
      _ ≤ max M_R M_L * Real.exp ((b - a) ^ 2 / 10) := by gcongr; exact le_max_right _ _
      _ = C_max := by ring
  have hPL := PhragmenLindelof.vertical_strip hH_fd hgrowth_H hle_a_H hle_b_H hs_a hs_b
  have hHs0 : ‖H s₀‖ = ‖g s₀‖ * P ^ ((s₀.re - b) / 2) := by
    dsimp [H]
    rw [norm_mul, norm_mul, hpow_norm, sub_self, sq, mul_zero, mul_zero, Complex.exp_zero,
      norm_one, mul_one]
  rw [hHs0] at hPL
  have hmul := mul_le_mul_of_nonneg_right hPL (by positivity : 0 ≤ P ^ ((b - s₀.re) / 2))
  have hcancel : P ^ ((s₀.re - b) / 2) * P ^ ((b - s₀.re) / 2) = 1 := by
    rw [← Real.rpow_add hP, show (s₀.re - b) / 2 + (b - s₀.re) / 2 = 0 by ring, Real.rpow_zero]
  calc ‖g s₀‖ = ‖g s₀‖ * (P ^ ((s₀.re - b) / 2) * P ^ ((b - s₀.re) / 2)) := by rw [hcancel, mul_one]
    _ = (‖g s₀‖ * P ^ ((s₀.re - b) / 2)) * P ^ ((b - s₀.re) / 2) := by ring
    _ ≤ C_max * P ^ ((b - s₀.re) / 2) := hmul


end StripPhragmenLindelof
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace StripPhragmenLindelof
open GammaRatioAllT

private lemma norm_LFunction_fe_of_im_ne_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ} (hs2 : s.re ≤ -(1 / 5 : ℝ))
    (him : s.im ≠ 0) :
    ‖DirichletCharacter.LFunction χ s‖ =
      (q : ℝ) ^ (1 / 2 - s.re) *
        ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ *
        ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖ := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : q ≠ 1 := by omega
  have hgf_ne : DirichletCharacter.gammaFactor χ⁻¹ (1 - s) ≠ 0 := by
    classical
    rw [DirichletCharacter.gammaFactor]
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hL_eq : DirichletCharacter.LFunction χ s =
      (q : ℂ) ^ (1 / 2 - s) * DirichletCharacter.rootNumber χ *
        (DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inr hq1)]
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe, show (1 - s - 1 / 2 : ℂ) = 1 / 2 - s by ring]
    have hL1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) =
        DirichletCharacter.LFunction χ⁻¹ (1 - s) * DirichletCharacter.gammaFactor χ⁻¹ (1 - s) :=
      ((eq_div_iff hgf_ne).mp
        (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (.inr hq1))).symm
    rw [hL1]; ring
  rw [hL_eq, norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0, DirichletCharacter.norm_rootNumber hχ, mul_one]
  congr 2
  simp

private lemma norm_LFunction_one_sub_le_six {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re ≤ -(1 / 5 : ℝ)) :
    ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖ ≤ 6 := by
  have h1s_re : 1 < (1 - s).re := by simp; linarith
  have hle := DirichletBasics.norm_LFunction_le_zeta χ⁻¹ h1s_re
  have hz_mono : ‖riemannZeta ((1 - s).re : ℂ)‖ ≤ ‖riemannZeta ((6 / 5 : ℝ) : ℂ)‖ := by
    rw [TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow (by simpa using h1s_re),
      TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow (by norm_num)]
    refine Summable.tsum_le_tsum (fun n => by
      by_cases hn : n = 0
      · subst hn
        simp only [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 - s).re ≠ 0),
          Real.zero_rpow (by norm_num : -(6 / 5 : ℝ) ≠ 0), le_refl]
      · exact Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
          (by simp only [Complex.sub_re, Complex.one_re]; linarith))
      (Real.summable_nat_rpow.mpr (by linarith))
      (Real.summable_nat_rpow.mpr (by norm_num))
  have hz6 : ‖riemannZeta ((6 / 5 : ℝ) : ℂ)‖ ≤ 6 := by
    have hz := TernaryGoldbach.RSBounds.CenterNumerics.zeta_tail_upper (σ := 6 / 5)
      (by norm_num) (N := 1) (by norm_num)
    norm_num [TernaryGoldbach.RSBounds.CenterNumerics.rpowSum] at hz
    simpa using hz
  exact hle.trans (hz_mono.trans hz6)

theorem norm_LFunction_left_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs1 : -(7 / 20 : ℝ) ≤ s.re) (hs2 : s.re ≤ -(1 / 5 : ℝ)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hbase : ∀ z : ℂ, -(7 / 20 : ℝ) ≤ z.re → z.re ≤ -(1 / 5 : ℝ) → z.im ≠ 0 →
      ‖DirichletCharacter.LFunction χ z‖ ≤
        (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
    intro z hz1 hz2 hzim
    rw [norm_LFunction_fe_of_im_ne_zero hq hχ hz2 hzim]
    have hgamma := norm_gammaFactor_ratio_left_le χ hz1 hz2 hzim
    have hL6 := norm_LFunction_one_sub_le_six χ hz2
    have hpow_comb : (q : ℝ) ^ (1 / 2 - z.re) * ((|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re) =
        ((q : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
      rw [← Real.mul_rpow hq0.le (by positivity)]
      congr 1; ring
    calc
      (q : ℝ) ^ (1 / 2 - z.re) *
          ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - z) / DirichletCharacter.gammaFactor χ z‖ *
          ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
        ≤ (q : ℝ) ^ (1 / 2 - z.re) * ((5 / 2 : ℝ) * ((|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re)) *
            6 := by gcongr
      _ = (5 / 2 * 6 : ℝ) * ((q : ℝ) ^ (1 / 2 - z.re) *
            ((|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re)) := by ring
      _ = (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
          rw [hpow_comb]
  by_cases him0 : s.im = 0
  · have hcont1 : ContinuousAt (fun ε : ℝ => ‖DirichletCharacter.LFunction χ (s + (ε : ℂ) * I)‖) 0 :=
      ((DirichletCharacter.differentiable_LFunction hχ1).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.continuousAt
    have hcont2 : ContinuousAt (fun ε : ℝ =>
        (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re)) 0 := by
      refine Continuous.continuousAt ?_
      refine continuous_const.mul (Continuous.rpow ?_ continuous_const fun ε => Or.inl ?_)
      · exact ((continuous_const.mul ((continuous_abs.comp (continuous_const.add continuous_id)).add
          continuous_const)).div_const _)
      · positivity
    have hnear : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
        ‖DirichletCharacter.LFunction χ (s + (ε : ℂ) * I)‖ ≤
          (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε => ?_)
      have him_ne : (s + (ε : ℂ) * I).im ≠ 0 := by simpa [him0] using hε
      have hre_eq : (s + (ε : ℂ) * I).re = s.re := by simp
      have hb := hbase (s + (ε : ℂ) * I) (by simpa [hre_eq] using hs1)
        (by simpa [hre_eq] using hs2) him_ne
      simpa [hre_eq] using hb
    have ht1 : Tendsto (fun ε : ℝ => ‖DirichletCharacter.LFunction χ (s + (ε : ℂ) * I)‖)
        (𝓝[≠] 0) (𝓝 ‖DirichletCharacter.LFunction χ s‖) := by
      simpa using hcont1.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun ε : ℝ =>
        (5 / 2 * 6 : ℝ) * ((q : ℝ) * (|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))
        (𝓝[≠] 0)
        (𝓝 ((5 / 2 * 6 : ℝ) * ((q : ℝ) * (|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))) := by
      simpa using hcont2.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2 hnear
  · exact hbase s hs1 hs2 him0

theorem norm_LFunction_strip_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs1 : -(1 / 5 : ℝ) ≤ s.re) (hs2 : s.re ≤ 6 / 5) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (13 / 10 : ℝ) * (17 / 10 * 6) *
        ((q : ℝ) * (|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2) := by
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hfd : DiffContOnCl ℂ (DirichletCharacter.LFunction χ)
      (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5)) :=
    (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.diffContOnCl
  have hle_b : ∀ z : ℂ, z.re = 6 / 5 → ‖DirichletCharacter.LFunction χ z‖ ≤ 17 / 10 * 6 := by
    intro z hzb
    have hz_eq : z = (6 / 5 : ℂ) + z.im * I := by
      apply Complex.ext <;> simp [hzb]
    rw [hz_eq]
    exact (DirichletBasics.LFunction_six_fifths_upper χ z.im).trans (by norm_num)
  have hle_a : ∀ z : ℂ, z.re = -(1 / 5 : ℝ) →
      ‖DirichletCharacter.LFunction χ z‖ ≤
        (17 / 10 * 6 : ℝ) * ((q : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
    intro z hza
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hbase : ∀ w : ℂ, w.re = -(1 / 5 : ℝ) → w.im ≠ 0 →
        ‖DirichletCharacter.LFunction χ w‖ ≤ (17 / 10 * 6 : ℝ) *
          ((q : ℝ) * (|w.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
      intro w hwa hwim
      rw [norm_LFunction_fe_of_im_ne_zero hq hχ hwa.le hwim]
      have hgamma := norm_gammaFactor_ratio_strip_le χ hwa hwim
      have hL6 := norm_LFunction_one_sub_le_six χ hwa.le
      have hpow_comb : (q : ℝ) ^ (1 / 2 - w.re) *
            ((|w.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - w.re) =
          ((q : ℝ) * (|w.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
        rw [hwa, show (1 / 2 - -(1 / 5 : ℝ)) = (6 / 5 - -(1 / 5 : ℝ)) / 2 by norm_num,
          ← Real.mul_rpow hq0.le (by positivity)]
        congr 1; ring
      calc
        (q : ℝ) ^ (1 / 2 - w.re) *
            ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - w) / DirichletCharacter.gammaFactor χ w‖ *
            ‖DirichletCharacter.LFunction χ⁻¹ (1 - w)‖
          ≤ (q : ℝ) ^ (1 / 2 - w.re) *
              ((17 / 10 : ℝ) * ((|w.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - w.re)) * 6 := by
            gcongr
        _ = (17 / 10 * 6 : ℝ) * ((q : ℝ) ^ (1 / 2 - w.re) *
              ((|w.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - w.re)) := by ring
        _ = (17 / 10 * 6 : ℝ) *
              ((q : ℝ) * (|w.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
            rw [hpow_comb]
    by_cases him0 : z.im = 0
    · have hcont : ContinuousAt (fun ε : ℝ => ‖DirichletCharacter.LFunction χ (z + (ε : ℂ) * I)‖) 0 :=
        ((DirichletCharacter.differentiable_LFunction hχ1).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.continuousAt
      have hrhs_cont : ContinuousAt (fun ε : ℝ =>
          (17 / 10 * 6 : ℝ) * ((q : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^
            ((6 / 5 - -(1 / 5 : ℝ)) / 2)) 0 := by
        refine Continuous.continuousAt ?_
        refine continuous_const.mul (Continuous.rpow ?_ continuous_const fun ε => Or.inl ?_)
        · exact ((continuous_const.mul ((continuous_abs.comp (continuous_const.add continuous_id)).add
            continuous_const)).div_const _)
        · positivity
      have hnear : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
          ‖DirichletCharacter.LFunction χ (z + (ε : ℂ) * I)‖ ≤
            (17 / 10 * 6 : ℝ) * ((q : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^
              ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
        refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε => ?_)
        have him_ne : (z + (ε : ℂ) * I).im ≠ 0 := by simpa [him0] using hε
        have hre_eq : (z + (ε : ℂ) * I).re = -(1 / 5 : ℝ) := by simpa using hza
        simpa using hbase (z + (ε : ℂ) * I) hre_eq him_ne
      have ht1 : Tendsto (fun ε : ℝ => ‖DirichletCharacter.LFunction χ (z + (ε : ℂ) * I)‖)
          (𝓝[≠] 0) (𝓝 ‖DirichletCharacter.LFunction χ z‖) := by
        simpa using hcont.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun ε : ℝ => (17 / 10 * 6 : ℝ) *
            ((q : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2))
          (𝓝[≠] 0)
          (𝓝 ((17 / 10 * 6 : ℝ) * ((q : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^
            ((6 / 5 - -(1 / 5 : ℝ)) / 2))) := by
        simpa using hrhs_cont.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto ht1 ht2 hnear
    · exact hbase z hza him0
  have hPL := strip_phragmen_lindelof (a := -(1 / 5)) (b := 6 / 5) (M_R := 17 / 10 * 6)
    (M_L := 17 / 10 * 6) (Q := q) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast (by omega : 1 ≤ q)) hfd (LFunction_isBigO_strip hq χ) hle_b hle_a hs1 hs2
  have hexp_pl : Real.exp (((6 / 5 : ℝ) - -(1 / 5 : ℝ)) ^ 2 / 10) ≤ 13 / 10 := by
    have h := Real.exp_bound' (x := (49 / 250 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    convert (by linarith : Real.exp (49 / 250 : ℝ) ≤ 13 / 10) using 2
    norm_num
  have hmax : max (17 / 10 * 6 : ℝ) (17 / 10 * 6) = 17 / 10 * 6 := max_self _
  rw [hmax] at hPL
  refine hPL.trans ?_
  gcongr

theorem norm_zeta_left_le {s : ℂ}
    (hs1 : -(7 / 20 : ℝ) ≤ s.re) (hs2 : s.re ≤ -(1 / 5 : ℝ)) :
    ‖riemannZeta s‖ ≤
      (5 / 2 * 6 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  let χ₁ : DirichletCharacter ℂ 1 := 1
  have hbase : ∀ z : ℂ, -(7 / 20 : ℝ) ≤ z.re → z.re ≤ -(1 / 5 : ℝ) → z.im ≠ 0 →
      ‖riemannZeta z‖ ≤ (5 / 2 * 6 : ℝ) * ((|z.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
    intro z hz1 hz2 hzim
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz2; norm_num at hz2
    have h1z_re : 1 < (1 - z).re := by simp; linarith
    have hgf_ne : DirichletCharacter.gammaFactor χ₁⁻¹ (1 - z) ≠ 0 := by
      have hev' : χ₁⁻¹.Even := (DirichletBasics.even_inv_iff χ₁).mpr (by simp [χ₁, DirichletCharacter.Even])
      rw [hev'.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hz_eq : riemannZeta z =
        (DirichletCharacter.gammaFactor χ₁⁻¹ (1 - z) / DirichletCharacter.gammaFactor χ₁ z) *
          riemannZeta (1 - z) := by
      have h1 := DirichletCharacter.LFunction_modOne_eq (χ := χ₁)
      have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₁ z (.inl hz0)
      have hfe := (DirichletCharacter.isPrimitive_one_level_one).completedLFunction_one_sub (1 - z)
      simp only [sub_sub_cancel, Nat.cast_one, one_cpow, one_mul,
        DirichletCharacter.rootNumber_modOne] at hfe
      have hL1 : DirichletCharacter.completedLFunction χ₁⁻¹ (1 - z) =
          riemannZeta (1 - z) * DirichletCharacter.gammaFactor χ₁⁻¹ (1 - z) := by
        have h3 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₁⁻¹ (1 - z)
          (.inl (fun h => by rw [h] at h1z_re; simp at h1z_re; linarith))
        have h1' : DirichletCharacter.LFunction χ₁⁻¹ (1 - z) = riemannZeta (1 - z) := by
          have : χ₁⁻¹ = (1 : DirichletCharacter ℂ 1) := by ext; simp [χ₁]
          rw [this, h1]
        rw [h1'] at h3
        exact ((eq_div_iff hgf_ne).mp h3).symm
      calc riemannZeta z = DirichletCharacter.LFunction χ₁ z := by rw [h1]
        _ = DirichletCharacter.completedLFunction χ₁ z / DirichletCharacter.gammaFactor χ₁ z := h2
        _ = DirichletCharacter.completedLFunction χ₁⁻¹ (1 - z) / DirichletCharacter.gammaFactor χ₁ z := by
            rw [hfe]
        _ = (DirichletCharacter.gammaFactor χ₁⁻¹ (1 - z) / DirichletCharacter.gammaFactor χ₁ z) *
              riemannZeta (1 - z) := by
            rw [hL1]; ring
    rw [hz_eq, norm_mul]
    have hgamma := norm_gammaFactor_ratio_left_le χ₁ hz1 hz2 hzim
    have hZ6 : ‖riemannZeta (1 - z)‖ ≤ 6 := by
      have hz_eq' : riemannZeta (1 - z) = DirichletCharacter.LFunction χ₁⁻¹ (1 - z) := by
        have : χ₁⁻¹ = (1 : DirichletCharacter ℂ 1) := by ext; simp [χ₁]
        rw [this, DirichletCharacter.LFunction_modOne_eq]
      rw [hz_eq']
      exact norm_LFunction_one_sub_le_six χ₁ hz2
    exact (mul_le_mul hgamma hZ6 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases him0 : s.im = 0
  · have hs1_ne : s ≠ 1 := fun h => by rw [h] at hs2; norm_num at hs2
    have hcont1 : ContinuousAt (fun ε : ℝ => ‖riemannZeta (s + (ε : ℂ) * I)‖) 0 := by
      have hline : ContinuousAt (fun ε : ℝ => s + (ε : ℂ) * I) 0 :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      have hzeta : ContinuousAt riemannZeta (s + ((0 : ℝ) : ℂ) * I) := by
        simpa using (differentiableAt_riemannZeta hs1_ne).continuousAt
      exact (hzeta.comp_of_eq hline (by simp)).norm
    have hcont2 : ContinuousAt (fun ε : ℝ =>
        (5 / 2 * 6 : ℝ) * ((|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re)) 0 := by
      refine Continuous.continuousAt ?_
      refine continuous_const.mul (Continuous.rpow ?_ continuous_const fun ε => Or.inl ?_)
      · exact (((continuous_abs.comp (continuous_const.add continuous_id)).add
          continuous_const).div_const _)
      · positivity
    have hnear : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
        ‖riemannZeta (s + (ε : ℂ) * I)‖ ≤
          (5 / 2 * 6 : ℝ) * ((|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε => ?_)
      have him_ne : (s + (ε : ℂ) * I).im ≠ 0 := by simpa [him0] using hε
      have hre_eq : (s + (ε : ℂ) * I).re = s.re := by simp
      simpa [hre_eq] using hbase (s + (ε : ℂ) * I) (by linarith) (by linarith) him_ne
    have ht1 : Tendsto (fun ε : ℝ => ‖riemannZeta (s + (ε : ℂ) * I)‖) (𝓝[≠] 0) (𝓝 ‖riemannZeta s‖) := by
      simpa using hcont1.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun ε : ℝ =>
        (5 / 2 * 6 : ℝ) * ((|s.im + ε| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))
        (𝓝[≠] 0) (𝓝 ((5 / 2 * 6 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))) := by
      simpa using hcont2.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2 hnear
  · exact hbase s hs1 hs2 him0

noncomputable def zetaMod (z : ℂ) : ℂ :=
  Function.update (fun s : ℂ => (s - 1) / (s + 2) * riemannZeta s) 1 (1 / 3) z

lemma zetaMod_eq_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaMod z = (z - 1) / (z + 2) * riemannZeta z :=
  Function.update_of_ne hz (1 / 3) (fun s : ℂ => (s - 1) / (s + 2) * riemannZeta s)

set_option maxHeartbeats 800000 in
theorem norm_zetaMod_strip_le {s : ℂ}
    (hs1 : -(1 / 5 : ℝ) ≤ s.re) (hs2 : s.re ≤ 6 / 5) :
    ‖zetaMod s‖ ≤
      (13 / 10 : ℝ) * (17 / 10 * 6) * ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2) := by
  have hdiff_on : DifferentiableOn ℂ zetaMod {z : ℂ | z ≠ -2} := by
    let g : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
    have hg_diff : Differentiable ℂ g := by
      rw [← differentiableOn_univ,
        ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
      refine ⟨DifferentiableOn.congr (f := fun s : ℂ => (s - 1) * riemannZeta s)
        (fun z hz => DifferentiableAt.differentiableWithinAt <|
          (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta (Set.mem_sdiff_singleton.mp hz).2))
        (fun z hz => Function.update_of_ne (Set.mem_sdiff_singleton.mp hz).2 _ _),
        continuousAt_update_same.mpr riemannZeta_residue_one⟩
    have heq : Set.EqOn zetaMod (fun z => g z / (z + 2)) {z : ℂ | z ≠ -2} := by
      intro z hz
      by_cases h1 : z = 1
      · subst h1
        simp only [zetaMod, g, Function.update_self]
        norm_num
      · simp only [zetaMod, g, Function.update_of_ne h1]
        ring
    refine DifferentiableOn.congr ?_ heq
    intro z hz
    exact ((hg_diff z).div (differentiableAt_id.add_const 2)
      (fun h0 => hz (eq_neg_of_add_eq_zero_left h0))).differentiableWithinAt
  have hsub : Complex.re ⁻¹' Set.Icc (-(1 / 5 : ℝ)) (6 / 5) ⊆ {z : ℂ | z ≠ -2} := by
    intro z hz h2; rw [h2] at hz; simp at hz; linarith [hz.1]
  have hfd : DiffContOnCl ℂ zetaMod (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5)) := by
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5)) ⊆
        Complex.re ⁻¹' Set.Icc (-(1 / 5 : ℝ)) (6 / 5) :=
      IsClosed.closure_subset_iff (isClosed_Icc.preimage Complex.continuous_re) |>.mpr
        (Set.preimage_mono Set.Ioo_subset_Icc_self)
    have hdon := hdiff_on.mono hsub
    exact ⟨hdon.mono (fun z hz => Set.Ioo_subset_Icc_self hz),
      (hdon.continuousOn.mono hcl).mono subset_rfl⟩
  have hgrowth : zetaMod =O[comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-(1 / 5 : ℝ)) (6 / 5))]
      fun z : ℂ => Real.exp (1 * Real.exp (1 * |z.im|)) := by
    refine zetaMod_isBigO_strip.congr' ?_ Filter.EventuallyEq.rfl
    have hev : ∀ᶠ z in comap ((abs : ℝ → ℝ) ∘ Complex.im) atTop, z ≠ 1 := by
      refine Filter.eventually_comap.mpr ((Filter.eventually_ge_atTop 1).mono fun t ht x hx => ?_)
      intro h1; subst h1; simp [Function.comp_def] at hx; linarith
    exact (hev.filter_mono inf_le_left).mono fun z hz => (zetaMod_eq_of_ne_one hz).symm
  have hrat_le : ∀ z : ℂ, -(1 / 5 : ℝ) ≤ z.re → ‖(z - 1) / (z + 2)‖ ≤ 1 := by
    intro z hz
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    norm_num
    nlinarith
  have hle_b : ∀ z : ℂ, z.re = 6 / 5 → ‖zetaMod z‖ ≤ 17 / 10 * 6 := by
    intro z hzb
    have hz1 : z ≠ 1 := fun h => by rw [h] at hzb; simp at hzb; norm_num at hzb
    rw [zetaMod_eq_of_ne_one hz1, norm_mul]
    have hZ6 : ‖riemannZeta z‖ ≤ 6 := by
      have hz_eq : riemannZeta z = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
          ((6 / 5 : ℂ) + z.im * I) := by
        rw [DirichletCharacter.LFunction_modOne_eq]
        congr 1; apply Complex.ext <;> simp [hzb]
      rw [hz_eq]
      exact DirichletBasics.LFunction_six_fifths_upper _ z.im
    calc ‖(z - 1) / (z + 2)‖ * ‖riemannZeta z‖
        ≤ 1 * 6 := mul_le_mul (hrat_le z (by linarith)) hZ6 (norm_nonneg _) zero_le_one
      _ ≤ 17 / 10 * 6 := by norm_num
  have hle_a : ∀ z : ℂ, z.re = -(1 / 5 : ℝ) →
      ‖zetaMod z‖ ≤ (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^
        ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
    intro z hza
    have hz1 : z ≠ 1 := fun h => by rw [h] at hza; simp at hza; norm_num at hza
    rw [zetaMod_eq_of_ne_one hz1, norm_mul]
    let χ₁ : DirichletCharacter ℂ 1 := 1
    have hbase : ∀ w : ℂ, w.re = -(1 / 5 : ℝ) → w.im ≠ 0 →
        ‖riemannZeta w‖ ≤ (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|w.im| + 5) / (2 * Real.pi)) ^
          ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
      intro w hwa hwim
      have hw0 : w ≠ 0 := fun h => by rw [h] at hwa; simp at hwa
      have h1w_re : (1 - w).re = 6 / 5 := by simp [hwa]; norm_num
      have hgf_ne : DirichletCharacter.gammaFactor χ₁⁻¹ (1 - w) ≠ 0 := by
        have hev' : χ₁⁻¹.Even := (DirichletBasics.even_inv_iff χ₁).mpr (by simp [χ₁, DirichletCharacter.Even])
        rw [hev'.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      have hw_eq : riemannZeta w =
          (DirichletCharacter.gammaFactor χ₁⁻¹ (1 - w) / DirichletCharacter.gammaFactor χ₁ w) *
            riemannZeta (1 - w) := by
        have h1 := DirichletCharacter.LFunction_modOne_eq (χ := χ₁)
        have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₁ w (.inl hw0)
        have hfe := (DirichletCharacter.isPrimitive_one_level_one).completedLFunction_one_sub (1 - w)
        simp only [sub_sub_cancel, Nat.cast_one, one_cpow, one_mul,
          DirichletCharacter.rootNumber_modOne] at hfe
        have hL1 : DirichletCharacter.completedLFunction χ₁⁻¹ (1 - w) =
            riemannZeta (1 - w) * DirichletCharacter.gammaFactor χ₁⁻¹ (1 - w) := by
          have h3 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₁⁻¹ (1 - w)
            (.inl (fun h => by rw [h] at h1w_re; simp at h1w_re; norm_num at h1w_re))
          have h1' : DirichletCharacter.LFunction χ₁⁻¹ (1 - w) = riemannZeta (1 - w) := by
            have : χ₁⁻¹ = (1 : DirichletCharacter ℂ 1) := by ext; simp [χ₁]
            rw [this, h1]
          rw [h1'] at h3
          exact ((eq_div_iff hgf_ne).mp h3).symm
        calc riemannZeta w = DirichletCharacter.LFunction χ₁ w := by rw [h1]
          _ = DirichletCharacter.completedLFunction χ₁ w / DirichletCharacter.gammaFactor χ₁ w := h2
          _ = DirichletCharacter.completedLFunction χ₁⁻¹ (1 - w) / DirichletCharacter.gammaFactor χ₁ w := by
              rw [hfe]
          _ = (DirichletCharacter.gammaFactor χ₁⁻¹ (1 - w) / DirichletCharacter.gammaFactor χ₁ w) *
                riemannZeta (1 - w) := by rw [hL1]; ring
      rw [hw_eq, norm_mul]
      have hgamma := norm_gammaFactor_ratio_strip_le χ₁ hwa hwim
      rw [hwa] at hgamma
      have hZ6 : ‖riemannZeta (1 - w)‖ ≤ 6 := by
        have hz_eq' : riemannZeta (1 - w) = DirichletCharacter.LFunction χ₁⁻¹ (1 - w) := by
          have : χ₁⁻¹ = (1 : DirichletCharacter ℂ 1) := by ext; simp [χ₁]
          rw [this, DirichletCharacter.LFunction_modOne_eq]
        rw [hz_eq']
        exact norm_LFunction_one_sub_le_six χ₁ hwa.le
      calc ‖DirichletCharacter.gammaFactor χ₁⁻¹ (1 - w) / DirichletCharacter.gammaFactor χ₁ w‖ *
            ‖riemannZeta (1 - w)‖
          ≤ ((17 / 10 : ℝ) * ((|w.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - -(1 / 5 : ℝ))) * 6 := by
            gcongr
        _ = (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|w.im| + 5) / (2 * Real.pi)) ^
              ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
            rw [show (1 / 2 - -(1 / 5 : ℝ)) = (6 / 5 - -(1 / 5 : ℝ)) / 2 by norm_num]
            ring
    have hZ_norm : ‖riemannZeta z‖ ≤ (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^
        ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
      by_cases him0 : z.im = 0
      · have hcont1 : ContinuousAt (fun ε : ℝ => ‖riemannZeta (z + (ε : ℂ) * I)‖) 0 := by
          have hline : ContinuousAt (fun ε : ℝ => z + (ε : ℂ) * I) 0 :=
            continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          have hzeta : ContinuousAt riemannZeta (z + ((0 : ℝ) : ℂ) * I) := by
            simpa using (differentiableAt_riemannZeta hz1).continuousAt
          exact (hzeta.comp_of_eq hline (by simp)).norm
        have hcont2 : ContinuousAt (fun ε : ℝ =>
            (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^
              ((6 / 5 - -(1 / 5 : ℝ)) / 2)) 0 := by
          refine Continuous.continuousAt ?_
          refine continuous_const.mul (Continuous.rpow ?_ continuous_const fun ε => Or.inl ?_)
          · exact ((continuous_const.mul ((continuous_abs.comp (continuous_const.add continuous_id)).add
              continuous_const)).div_const _)
          · positivity
        have hnear : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ‖riemannZeta (z + (ε : ℂ) * I)‖ ≤
            (17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^
              ((6 / 5 - -(1 / 5 : ℝ)) / 2) := by
          refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε => ?_)
          have him_ne : (z + (ε : ℂ) * I).im ≠ 0 := by simpa [him0] using hε
          have hre_eq : (z + (ε : ℂ) * I).re = -(1 / 5 : ℝ) := by simpa using hza
          simpa using hbase (z + (ε : ℂ) * I) hre_eq him_ne
        have ht1 : Tendsto (fun ε : ℝ => ‖riemannZeta (z + (ε : ℂ) * I)‖) (𝓝[≠] 0) (𝓝 ‖riemannZeta z‖) := by
          simpa using hcont1.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun ε : ℝ => (17 / 10 * 6 : ℝ) *
              ((1 : ℝ) * (|z.im + ε| + 5) / (2 * Real.pi)) ^ ((6 / 5 - -(1 / 5 : ℝ)) / 2))
            (𝓝[≠] 0) (𝓝 ((17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^
              ((6 / 5 - -(1 / 5 : ℝ)) / 2))) := by
          simpa using hcont2.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto ht1 ht2 hnear
      · exact hbase z hza him0
    calc ‖(z - 1) / (z + 2)‖ * ‖riemannZeta z‖
        ≤ 1 * ((17 / 10 * 6 : ℝ) * ((1 : ℝ) * (|z.im| + 5) / (2 * Real.pi)) ^
            ((6 / 5 - -(1 / 5 : ℝ)) / 2)) :=
          mul_le_mul (hrat_le z (by linarith)) hZ_norm (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have hPL := strip_phragmen_lindelof (a := -(1 / 5)) (b := 6 / 5) (M_R := 17 / 10 * 6)
    (M_L := 17 / 10 * 6) (Q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl 1) hfd hgrowth hle_b hle_a hs1 hs2
  have hexp_pl : Real.exp (((6 / 5 : ℝ) - -(1 / 5 : ℝ)) ^ 2 / 10) ≤ 13 / 10 := by
    have h := Real.exp_bound' (x := (49 / 250 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    convert (by linarith : Real.exp (49 / 250 : ℝ) ≤ 13 / 10) using 2
    norm_num
  have hmax : max (17 / 10 * 6 : ℝ) (17 / 10 * 6) = 17 / 10 * 6 := max_self _
  rw [hmax, one_mul] at hPL
  refine hPL.trans ?_
  gcongr


end StripPhragmenLindelof
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletGammaPhaseOdd

lemma im_digamma_nonneg {w : ℂ} (hw_re : 0 < w.re) (hw_im : 0 ≤ w.im) :
    0 ≤ (Complex.digamma w).im := by
  rw [GammaSolution.digamma_eq_gaussSum hw_re, GammaSolution.gaussSum, Complex.add_im,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
  have hs := GammaSolution.summable_gaussTerm
    (GammaSolution.ne_neg_natCast_of_mem (GammaSolution.mem_rightHalfPlane_iff.mpr hw_re))
  have him : (∑' k, GammaSolution.gaussTerm w k).im =
      ∑' k, (GammaSolution.gaussTerm w k).im :=
    Complex.imCLM.map_tsum hs
  rw [him]
  refine tsum_nonneg fun k => ?_
  rw [GammaSolution.gaussTerm, Complex.sub_im]
  have h1 : (((k : ℂ) + 1)⁻¹).im = 0 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_im]
  have h2 : (((k : ℂ) + w)⁻¹).im = -w.im / Complex.normSq ((k : ℂ) + w) := by
    rw [Complex.inv_im]
    simp
  rw [h1, h2, zero_sub, neg_div, neg_neg]
  exact div_nonneg hw_im (Complex.normSq_nonneg _)

lemma im_digamma_ofReal {x : ℝ} (hx : 0 < x) : (Complex.digamma (x : ℂ)).im = 0 := by
  rw [GammaSolution.digamma_ofReal hx, Complex.ofReal_im]

lemma im_neg_inv_of_re_ge {a : ℝ} (ha : 0 < a) {w : ℂ} (hw_re : a ≤ w.re) (hw_im : 0 < w.im) :
    (-w⁻¹).im ≤ 1 / (2 * a) := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  have hpos : 0 < Complex.normSq w :=
    Complex.normSq_pos.mpr (fun h => by rw [h] at hw_im; simp at hw_im)
  have hns : 2 * a * w.im ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]
    have h2 : a ^ 2 ≤ w.re ^ 2 := sq_le_sq' (by linarith) hw_re
    have h3 : 0 ≤ (a - w.im) ^ 2 := sq_nonneg _
    nlinarith
  rw [div_le_div_iff₀ hpos (by positivity : 0 < 2 * a)]
  nlinarith

lemma digamma_im_upper_low {σ T : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2)
    (hT1 : 2 ≤ T) (hT2 : T ≤ 4) :
    (Complex.digamma (((σ : ℂ) + T * I) / 2)).im ≤ 16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13 := by
  let w : ℂ := ((σ : ℂ) + T * I) / 2
  have hw_re : 1 / 4 ≤ w.re := by simp [w, Complex.div_ofNat_re]; linarith
  have hw_im : w.im = T / 2 := by simp [w, Complex.div_ofNat_im]
  have hne : ∀ k : ℕ, w + (k : ℂ) ≠ 0 := fun k hk => by
    have := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hrec : Complex.digamma w =
      Complex.digamma (w + 4) - w⁻¹ - (w + 1)⁻¹ - (w + 2)⁻¹ - (w + 3)⁻¹ := by
    have h0 := Complex.digamma_apply_add_one w (fun m h => hne m (by linear_combination h))
    have h1 := Complex.digamma_apply_add_one (w + 1) (fun m h => hne (m + 1) (by push_cast; linear_combination h))
    have h2 := Complex.digamma_apply_add_one (w + 2) (fun m h => hne (m + 2) (by push_cast; linear_combination h))
    have h3 := Complex.digamma_apply_add_one (w + 3) (fun m h => hne (m + 3) (by push_cast; linear_combination h))
    rw [show w + 4 = w + 3 + 1 by ring, h3, show w + 3 = w + 2 + 1 by ring, h2,
      show w + 2 = w + 1 + 1 by ring, h1, h0]
    ring
  have him_shift : (Complex.digamma (w + 4)).im ≤ 16 / 17 := by
    have hre1 : (17 / 4 : ℝ) ≤ (w + 4).re := by simp [w, Complex.div_ofNat_re]; linarith
    have hre2 : (17 / 4 : ℝ) ≤ (((w + 4).re : ℝ) : ℂ).re := by simpa using hre1
    have hdiff := TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
      (N := 17 / 4) (by norm_num) hre1 hre2
    have hsub : (w + 4) - (((w + 4).re : ℝ) : ℂ) = ((T / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [w, Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < T / 2),
      Complex.norm_I, mul_one] at hdiff
    have him0 : (Complex.digamma (w + 4)).im =
        (Complex.digamma (w + 4) - Complex.digamma (((w + 4).re : ℝ) : ℂ)).im := by
      rw [Complex.sub_im, im_digamma_ofReal (by linarith), sub_zero]
    have h1 : (Complex.digamma (w + 4) - Complex.digamma (((w + 4).re : ℝ) : ℂ)).im ≤
        ‖Complex.digamma (w + 4) - Complex.digamma (((w + 4).re : ℝ) : ℂ)‖ :=
      (Complex.abs_im_le_norm _).trans' (le_abs_self _)
    rw [him0]
    refine h1.trans (hdiff.trans ?_)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 17 / 4)]
    linarith
  have hi0 : (-w⁻¹).im ≤ 1 := by
    have hpos : 0 < Complex.normSq w :=
      Complex.normSq_pos.mpr (fun h => by rw [h] at hw_im; simp at hw_im; linarith)
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, hw_im]
    have hns : (T / 2) ^ 2 ≤ Complex.normSq w := by
      rw [Complex.normSq_apply, hw_im]
      linarith [sq_nonneg w.re]
    rw [div_le_one hpos]
    nlinarith [sq_nonneg (T / 2 - 1)]
  have hi1 : (-(w + 1)⁻¹).im ≤ 2 / 5 := by
    refine (im_neg_inv_of_re_ge (a := 5 / 4) (by norm_num) (by simp; linarith) (by simp [hw_im]; linarith)).trans ?_
    norm_num
  have hi2 : (-(w + 2)⁻¹).im ≤ 2 / 9 := by
    refine (im_neg_inv_of_re_ge (a := 9 / 4) (by norm_num) (by simp; linarith) (by simp [hw_im]; linarith)).trans ?_
    norm_num
  have hi3 : (-(w + 3)⁻¹).im ≤ 2 / 13 := by
    refine (im_neg_inv_of_re_ge (a := 13 / 4) (by norm_num) (by simp; linarith) (by simp [hw_im]; linarith)).trans ?_
    norm_num
  rw [hrec]
  simp only [Complex.sub_im]
  simp only [Complex.neg_im] at hi0 hi1 hi2 hi3
  linarith

lemma digamma_im_upper_high {σ T : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) (hT : 4 ≤ T) :
    (Complex.digamma (((σ : ℂ) + T * I) / 2)).im ≤ Real.pi / 2 + 1 := by
  let w : ℂ := ((σ : ℂ) + T * I) / 2
  have hw_re : 0 < w.re := by simp [w, Complex.div_ofNat_re]; linarith
  have hw_im : w.im = T / 2 := by simp [w, Complex.div_ofNat_im]
  have hw_im_pos : 0 < w.im := by linarith
  have hst := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw_re
    (by rw [hw_im, abs_of_pos (by linarith)]; linarith)
  have hlog : (Complex.log w).im ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact (Complex.arg_lt_pi_div_two_iff.mpr (.inl hw_re)).le
  have hhalf : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / 4 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    have hwn : 2 ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w
      rw [hw_im, abs_of_pos (by linarith)] at this
      linarith
    rw [div_le_iff₀ (by linarith : 0 < ‖w‖)]
    linarith
  have hdiff : |(Complex.digamma w).im - (Complex.log w).im| ≤ 1 := by
    have h0 : ‖Complex.digamma w - Complex.log w‖ ≤ 3 / w.im ^ 2 + 1 / 4 := by
      calc ‖Complex.digamma w - Complex.log w‖
          = ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w‖ := by ring_nf
        _ ≤ ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ + ‖(1 / 2 : ℂ) / w‖ := norm_sub_le _ _
        _ ≤ 3 / w.im ^ 2 + 1 / 4 := add_le_add hst hhalf
    have hsq : 4 ≤ w.im ^ 2 := by rw [hw_im]; nlinarith
    have him : |(Complex.digamma w).im - (Complex.log w).im| ≤ ‖Complex.digamma w - Complex.log w‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    refine him.trans (h0.trans ?_)
    have : 3 / w.im ^ 2 ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    linarith
  linarith [(abs_le.mp hdiff).2]

theorem odd_gamma_phase_error {T : ℝ} (hT : 2 ≤ T) :
    |(2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi +
      (1 / Real.pi) *
        ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1))| ≤ 0.70 := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hp314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hgp := TernaryGoldbach.RSBounds.BacklundGammaPhase.gamma_phase_remainder_bound hT0
  have hmain_eq : 2 * (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8) / Real.pi =
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4 := by
    have hlog : Real.log (T / (2 * Real.exp 1)) = Real.log (T / 2) - 1 := by
      rw [show T / (2 * Real.exp 1) = (T / 2) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog]
    field_simp [hp.ne']
    ring
  have hmain_rem : |2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
      ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4)| ≤ 1 / (2 * Real.pi * T) := by
    have he : 2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
        ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4) =
        (2 / Real.pi) *
          (TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T -
            T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8) := by
      rw [← hmain_eq]
      ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    refine (mul_le_mul_of_nonneg_left hgp (by positivity)).trans_eq ?_
    ring
  let I_odd : ℝ :=
    (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im
  have hcont : ContinuousOn (fun σ : ℝ => (Complex.digamma (((σ : ℂ) + T * I) / 2)).im)
      (Set.Icc (1 / 2) (3 / 2)) := by
    have hline : Continuous (fun σ : ℝ => ((σ : ℂ) + T * I) / 2) :=
      (Complex.continuous_ofReal.add continuous_const).div_const 2
    have hmem : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        ((σ : ℂ) + T * I) / 2 ∈ GammaSolution.rightHalfPlane := by
      intro σ hσ
      rw [GammaSolution.mem_rightHalfPlane_iff, Complex.div_ofNat_re, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [hσ.1]
    exact Complex.continuous_im.comp_continuousOn
      (GammaSolution.analyticOnNhd_digamma.continuousOn.comp hline.continuousOn hmem)
  have hint_nonneg : 0 ≤ I_odd := by
    dsimp [I_odd]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun σ hσ => ?_)
    exact im_digamma_nonneg (by simp [Complex.div_ofNat_re]; linarith [hσ.1])
      (by simp [Complex.div_ofNat_im]; linarith)
  have hint_upper : I_odd ≤ if T ≤ 4 then
      (16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13) / Real.pi else 1 / 2 + 1 / Real.pi := by
    dsimp [I_odd]
    split_ifs with hT4
    · have hi : ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im ≤
          ∫ _σ in (1 / 2 : ℝ)..(3 / 2), (16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable_of_Icc (by norm_num))
          (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))
          fun σ hσ => digamma_im_upper_low hσ.1 hσ.2 hT hT4
      rw [intervalIntegral.integral_const, smul_eq_mul, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, one_mul] at hi
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hi hp.le
    · have hT4' : 4 ≤ T := le_of_not_ge hT4
      have hi : ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im ≤
          ∫ _σ in (1 / 2 : ℝ)..(3 / 2), (Real.pi / 2 + 1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcont.intervalIntegrable_of_Icc (by norm_num))
          (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))
          fun σ hσ => digamma_im_upper_high hσ.1 hσ.2 hT4'
      rw [intervalIntegral.integral_const, smul_eq_mul, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, one_mul] at hi
      calc (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im
          ≤ (1 / Real.pi) * (Real.pi / 2 + 1) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 1 / 2 + 1 / Real.pi := by field_simp [hp.ne']
  have hsplit : (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi + I_odd) -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) =
      (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
        ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4)) + (I_odd - 1 / 4) := by ring
  rw [show (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im = I_odd from rfl,
    hsplit]
  refine (abs_add_le _ _).trans ?_
  by_cases hT4 : T ≤ 4
  · rw [if_pos hT4] at hint_upper
    have hrem : 1 / (2 * Real.pi * T) ≤ 1 / (4 * 3.14) := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    have hpi_ub : (16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13 : ℝ) / Real.pi ≤
        (16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13 : ℝ) / 3.14 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp314.le
    have hIabs : |I_odd - 1 / 4| ≤ (16 / 17 + 1 + 2 / 5 + 2 / 9 + 2 / 13 : ℝ) / 3.14 - 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith
    linarith [hmain_rem, hrem, hIabs]
  · rw [if_neg hT4] at hint_upper
    have hT4' : 4 ≤ T := le_of_not_ge hT4
    have hrem : 1 / (2 * Real.pi * T) ≤ 1 / (8 * 3.14) := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    have hpi_ub : 1 / Real.pi ≤ 1 / (3.14 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hp314.le
    have hIabs : |I_odd - 1 / 4| ≤ 1 / 4 + 1 / (3.14 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    linarith [hmain_rem, hrem, hIabs]

theorem even_gamma_phase_error {T : ℝ} (hT : 2 ≤ T) :
    |2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1))| ≤ 0.33 := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hp314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hgp := TernaryGoldbach.RSBounds.BacklundGammaPhase.gamma_phase_remainder_bound hT0
  have hmain_eq : 2 * (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8) / Real.pi =
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4 := by
    have hlog : Real.log (T / (2 * Real.exp 1)) = Real.log (T / 2) - 1 := by
      rw [show T / (2 * Real.exp 1) = (T / 2) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog]
    field_simp [hp.ne']
    ring
  have he : 2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) =
      (2 / Real.pi) *
        (TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T -
          T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8) - 1 / 4 := by
    have hlog_eq : (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) =
        2 * (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8) / Real.pi + 1 / 4 := by
      linarith [hmain_eq]
    rw [hlog_eq]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hrem : (2 / Real.pi) * (1 / (4 * T)) ≤ 1 / (4 * 3.14) := by
    rw [show (2 / Real.pi) * (1 / (4 * T)) = 1 / (2 * Real.pi * T) by ring]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have h1 := (mul_le_mul_of_nonneg_left hgp (by positivity : 0 ≤ 2 / Real.pi)).trans hrem
  linarith

theorem abs_integral_oddGammaReflectionDifference_le {T δ : ℝ}
    (hT : 1 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 4) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ),
      (1 / 2) *
        ((Complex.digamma ((((2 - σ : ℝ) : ℂ) + T * I) / 2)).im -
         (Complex.digamma ((((σ + 1 : ℝ) : ℂ) + T * I) / 2)).im)| ≤ 4 / T := by
  have hT0 : 0 < T := by linarith
  let f : ℝ → ℝ := fun σ =>
    (1 / 2) *
      ((Complex.digamma ((((2 - σ : ℝ) : ℂ) + T * I) / 2)).im -
       (Complex.digamma ((((σ + 1 : ℝ) : ℂ) + T * I) / 2)).im)
  have hbound : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ), |f σ| ≤ 8 * (σ - 1 / 2) / T := by
    intro σ hσ
    have hσ0 : 1 / 2 ≤ σ := hσ.1
    have hσ2 : σ ≤ 5 / 4 := by linarith [hσ.2]
    let w₁ : ℂ := (((σ + 1 : ℝ) : ℂ) + T * I) / 2
    let w₂ : ℂ := (((2 - σ : ℝ) : ℂ) + T * I) / 2
    have hw1_re : 3 / 4 ≤ w₁.re := by simp [w₁, Complex.div_ofNat_re]; linarith
    have hw2_re : 3 / 8 ≤ w₂.re := by simp [w₂, Complex.div_ofNat_re]; linarith
    have hw1_im : w₁.im = T / 2 := by simp [w₁, Complex.div_ofNat_im]
    have hw2_im : w₂.im = T / 2 := by simp [w₂, Complex.div_ofNat_im]
    have hsub_w : w₂ - w₁ = (((1 / 2 - σ : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [w₁, w₂, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
    have hnorm_w : ‖w₂ - w₁‖ = σ - 1 / 2 := by
      rw [hsub_w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have hb : 0 < T / 2 := by positivity
    have h1re : 1 ≤ (w₂ + 2).re := by simp [w₂, Complex.div_ofNat_re]; linarith
    have h2re : 1 ≤ (w₁ + 2).re := by simp [w₁, Complex.div_ofNat_re]; linarith
    have hshift : ‖Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)‖ ≤ 8 * (σ - 1 / 2) / T := by
      by_cases hT4 : T ≤ 4
      · have hh := TernaryGoldbach.RSBounds.BacklundGammaReflection.norm_digamma_sub_le_of_one_le_re h1re h2re
        rw [add_sub_add_right_eq_sub, hnorm_w] at hh
        refine hh.trans ?_
        rw [le_div_iff₀ hT0]
        nlinarith
      · have hh := CH2Section81.norm_digamma_sub_le
          (show 0 < (w₂ + 2).re by linarith)
          (show 0 < (w₁ + 2).re by linarith)
          (by simp [hw1_im, hw2_im])
          (by simp [hw2_im]; linarith)
        have him2 : (w₂ + 2).im = T / 2 := by simp [hw2_im]
        rw [add_sub_add_right_eq_sub, hnorm_w, him2] at hh
        refine hh.trans_eq ?_
        field_simp [hT0.ne']
        ring
    have hrec0 := TernaryGoldbach.RSBounds.BacklundGammaReflection.norm_inverse_difference hb hw2_im hw1_im
    rw [hnorm_w] at hrec0
    have hrec1 := TernaryGoldbach.RSBounds.BacklundGammaReflection.norm_inverse_difference hb
      (show (w₂ + 1).im = T / 2 by simp [hw2_im]) (show (w₁ + 1).im = T / 2 by simp [hw1_im])
    rw [add_sub_add_right_eq_sub, hnorm_w] at hrec1
    have hdig : ‖Complex.digamma w₂ - Complex.digamma w₁‖ ≤ 16 * (σ - 1 / 2) / T := by
      rw [TernaryGoldbach.RSBounds.BacklundGammaReflection.digamma_eq_add_two_of_im_ne_zero (z := w₂)
          (by rw [hw2_im]; exact hb.ne'),
        TernaryGoldbach.RSBounds.BacklundGammaReflection.digamma_eq_add_two_of_im_ne_zero (z := w₁)
          (by rw [hw1_im]; exact hb.ne')]
      have he : (Complex.digamma (w₂ + 2) - w₂⁻¹ - (w₂ + 1)⁻¹) -
          (Complex.digamma (w₁ + 2) - w₁⁻¹ - (w₁ + 1)⁻¹) =
          (Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)) -
          (w₂⁻¹ - w₁⁻¹) - ((w₂ + 1)⁻¹ - (w₁ + 1)⁻¹) := by ring
      rw [he]
      have hquad : (σ - 1 / 2) / (T / 2) ^ 2 ≤ 4 * (σ - 1 / 2) / T := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hb) hT0]
        have : 0 ≤ (σ - 1 / 2) * T * (T - 1) := mul_nonneg (mul_nonneg (by linarith) hT0.le) (by linarith)
        nlinarith
      calc ‖(Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)) -
              (w₂⁻¹ - w₁⁻¹) - ((w₂ + 1)⁻¹ - (w₁ + 1)⁻¹)‖
          ≤ ‖Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)‖ +
              ‖w₂⁻¹ - w₁⁻¹‖ + ‖(w₂ + 1)⁻¹ - (w₁ + 1)⁻¹‖ := by
            linarith [norm_sub_le (Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)) (w₂⁻¹ - w₁⁻¹),
              norm_sub_le ((Complex.digamma (w₂ + 2) - Complex.digamma (w₁ + 2)) - (w₂⁻¹ - w₁⁻¹)) ((w₂ + 1)⁻¹ - (w₁ + 1)⁻¹)]
        _ ≤ 8 * (σ - 1 / 2) / T + (σ - 1 / 2) / (T / 2) ^ 2 + (σ - 1 / 2) / (T / 2) ^ 2 := by
            gcongr
        _ ≤ 8 * (σ - 1 / 2) / T + 4 * (σ - 1 / 2) / T + 4 * (σ - 1 / 2) / T := by gcongr
        _ = 16 * (σ - 1 / 2) / T := by ring
    have him : |(Complex.digamma w₂).im - (Complex.digamma w₁).im| ≤
        ‖Complex.digamma w₂ - Complex.digamma w₁‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    dsimp [f]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (mul_le_mul_of_nonneg_left (him.trans hdig) (by norm_num)).trans_eq (by ring)
  have hints : |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f σ| ≤ 4 * δ ^ 2 / T := by
    rw [← Real.norm_eq_abs, ← TernaryGoldbach.RSBounds.BacklundGammaReflection.integral_linear_majorant T δ]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      ((show Continuous (fun σ : ℝ => 8 * (σ - 1 / 2) / T) by fun_prop).intervalIntegrable _ _)
    filter_upwards [] with σ hσ
    rw [Real.norm_eq_abs]
    exact hbound σ (Set.Ioc_subset_Icc_self hσ)
  refine hints.trans ?_
  apply div_le_div_of_nonneg_right _ hT0.le
  nlinarith


end DirichletGammaPhaseOdd
end Conjectures.Goldbach.GmDirichletZeroCountAux
