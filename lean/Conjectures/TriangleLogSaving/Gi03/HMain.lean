import Conjectures.TriangleLogSaving.Gi03.HTransform

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Group D: the main term (conductor one) -/

/-- Group D helper: the weight x -> W(x/N) e(beta x) as a complex function. -/
noncomputable def D_f (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : ℝ) : ℂ :=
  ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x)

theorem D_f_support (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    {x : ℝ} (hx : D_f W N β x ≠ 0) :
    (N : ℝ) / 5 ≤ x ∧ x ≤ 4 * (N : ℝ) / 5 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hW0 : W (x / (N : ℝ)) ≠ 0 := by
    intro h0
    apply hx
    simp [D_f, h0]
  have hmem := hsupp (Function.mem_support.mpr hW0)
  constructor
  · have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  · have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith

open scoped ContDiff in
theorem D_f_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ ∞ (D_f W N β) := by
  have hW' : ContDiff ℝ ∞ W := contDiff_infty.mpr hW
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hW'.comp (contDiff_id.div_const _))
  have h2 : ContDiff ℝ ∞ (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * (β * x) : ℝ) : ℂ) * Complex.I)) := by
    refine Complex.contDiff_exp.comp ?_
    refine ContDiff.mul ?_ contDiff_const
    have h3 : ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.pi * (β * x)) :=
      contDiff_const.mul (contDiff_const.mul contDiff_id)
    exact Complex.ofRealCLM.contDiff.comp h3
  exact h1.mul h2

theorem D_f_hasCompactSupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (D_f W N β) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5)) ?_
  intro x hx
  exact D_f_support W hsupp N hN β (Function.mem_support.mp hx)

/-- Group D helper: the main term is the full integral of the weight. -/
theorem D_LC_one (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    LC W N β 1 = ∫ x : ℝ, D_f W N β x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [LC_eq_integral W hW hsupp N hN β 1]
  have h : ∀ x : ℝ, ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) * (x : ℂ) ^ ((1 : ℂ) - 1) =
      D_f W N β x := by
    intro x
    simp [D_f]
  simp only [h]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
  by_contra hne
  have h1 := (D_f_support W hsupp N hN β hne).1
  exact hx (Set.mem_Ioi.mpr (by linarith))

/-- Group D helper: the sum over all integers is the finite smooth sum. -/
theorem D_tsum_int (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    ∑' n : ℤ, D_f W N β (n : ℝ) = smoothSum W N β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [tsum_eq_sum (s := (Finset.Icc 1 N).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    unfold smoothSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [D_f, mul_comm]
  · intro b hb
    by_contra hne
    obtain ⟨h1, h2⟩ := D_f_support W hsupp N hN β hne
    have hb0 : 0 < b := by
      have : (0 : ℝ) < (b : ℝ) := by linarith
      exact_mod_cast this
    have hbN : b ≤ (N : ℤ) := by
      have : (b : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    apply hb
    rw [Finset.mem_map]
    refine ⟨b.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [Int.toNat_of_nonneg hb0.le]

open scoped FourierTransform in
/-- Group D helper: Fourier transform of the weight by rescaling to the window. -/
theorem D_fourier_eq (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β w : ℝ) :
    𝓕 (D_f W N β) w = ((N : ℝ) : ℂ) *
      ∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * (w - β)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [Real.fourier_real_eq]
  have h := MeasureTheory.Measure.integral_comp_div
    (fun u : ℝ => ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * (w - β))))) (N : ℝ)
  rw [abs_of_pos hNpos, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  simp only [D_f, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ee]
  have hr : 2 * Real.pi * -(v / (N : ℝ) * ((N : ℝ) * (w - β))) =
      2 * Real.pi * -(v * w) + 2 * Real.pi * (β * v) := by
    field_simp
    ring
  rw [hr, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

open scoped FourierTransform SchwartzMap ContDiff in
/-- Group D helper: quadratic decay of the Fourier transform of the complexified window. -/
theorem D_fourier_decay (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℝ,
      ξ ^ 2 * ‖∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ξ))‖ ≤ A := by
  have hsm : ContDiff ℝ ∞ (fun u : ℝ => ((W u : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hW)
  have hcs : HasCompactSupport (fun u : ℝ => ((W u : ℝ) : ℂ)) :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp).comp_left
      Complex.ofReal_zero
  obtain ⟨A, hA, h⟩ := (𝓕 (hcs.toSchwartzMap hsm)).decay 2 0
  refine ⟨A, hA.le, fun ξ => ?_⟩
  have h1 := h ξ
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h1
  have h2 : (𝓕 (hcs.toSchwartzMap hsm)) ξ =
      ∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ξ)) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only [HasCompactSupport.toSchwartzMap_toFun, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, ee]
    exact mul_comm _ _
  rw [h2] at h1
  exact h1

open scoped FourierTransform SchwartzMap ContDiff in
/-- Group D helper: Poisson summation; only the zero frequency survives up to O(1). -/
theorem D_main_term_poisson (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β : ℝ), 1 ≤ N → |β| ≤ 1 / 2 →
      ‖LC W N β 1 - smoothSum W N β‖ ≤ C * Real.sqrt (N : ℝ) := by
  obtain ⟨A, hA, hdecay⟩ := D_fourier_decay W hW hsupp
  have hsumm : Summable (fun k : ℤ => 4 * A * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _
  have hCnn : 0 ≤ ∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2) :=
    tsum_nonneg (fun k => by positivity)
  refine ⟨∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2), hCnn, ?_⟩
  intro N β hN hβ
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Poisson summation for the Schwartz function D_f
  have hP : ∑' n : ℤ, D_f W N β (0 + (n : ℝ)) =
      ∑' n : ℤ, 𝓕 (D_f W N β) (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle) :=
    SchwartzMap.tsum_eq_tsum_fourier
      ((D_f_hasCompactSupport W hsupp N hN β).toSchwartzMap (D_f_contDiff W hW N β)) 0
  have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  simp only [zero_add, hzero, fourier_eval_zero, mul_one] at hP
  rw [D_tsum_int W hsupp N hN β] at hP
  -- bound of the nonzero frequencies
  have hbound : ∀ k : ℤ, k ≠ 0 →
      ‖𝓕 (D_f W N β) (k : ℝ)‖ ≤ 4 * A * (1 / (k : ℝ) ^ 2) := by
    intro k hk
    rw [D_fourier_eq W N hN β k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hNpos]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hkb : |(k : ℝ)| / 2 ≤ |(k : ℝ) - β| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) β
      linarith
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    have hsq : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - β) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) hkb 2
      rw [sq_abs, div_pow, sq_abs] at h3
      linarith
    have hξ : (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 ≤ ((N : ℝ) * ((k : ℝ) - β)) ^ 2 := by
      calc (N : ℝ) ^ 2 * (k : ℝ) ^ 2 / 4 = (N : ℝ) ^ 2 * ((k : ℝ) ^ 2 / 4) := by ring
        _ ≤ (N : ℝ) ^ 2 * ((k : ℝ) - β) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((N : ℝ) * ((k : ℝ) - β)) ^ 2 := by ring
    have hd := hdecay ((N : ℝ) * ((k : ℝ) - β))
    have hI := le_trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)) hd
    rw [mul_one_div, le_div_iff₀ hk2]
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hN1) hNpos.le)
      (norm_nonneg (∫ u : ℝ, ((W u : ℝ) : ℂ) * ee (-(u * ((N : ℝ) * ((k : ℝ) - β))))))) hk2.le
    nlinarith [hnn, hI]
  -- remove the zero frequency
  have hh : ∀ k : ℤ, ‖(if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ))‖ ≤
      4 * A * (1 / (k : ℝ) ^ 2) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact hbound k hk
  have hhs : Summable (fun k : ℤ => if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) :=
    Summable.of_norm_bounded hsumm hh
  have hsplit : ∀ k : ℤ, 𝓕 (D_f W N β) (k : ℝ) =
      (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) +
        (if k = 0 then 𝓕 (D_f W N β) ((0 : ℤ) : ℝ) else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  have hG0 : 𝓕 (D_f W N β) ((0 : ℤ) : ℝ) = LC W N β 1 := by
    rw [D_LC_one W (hW 0).continuous hsupp N hN β, Real.fourier_real_eq]
    simp
  have hGsum : ∑' k : ℤ, 𝓕 (D_f W N β) (k : ℝ) =
      ∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) + LC W N β 1 := by
    rw [tsum_congr hsplit,
      Summable.tsum_add hhs (hasSum_ite_eq (0 : ℤ) (𝓕 (D_f W N β) ((0 : ℤ) : ℝ))).summable,
      tsum_ite_eq, hG0]
  have hdiff : LC W N β 1 - smoothSum W N β =
      -∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ)) := by
    rw [hP, hGsum]
    ring
  rw [hdiff, norm_neg]
  calc ‖∑' k : ℤ, (if k = 0 then (0 : ℂ) else 𝓕 (D_f W N β) (k : ℝ))‖
      ≤ ∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2) := tsum_of_norm_bounded hsumm.hasSum hh
    _ ≤ (∑' k : ℤ, 4 * A * (1 / (k : ℝ) ^ 2)) * Real.sqrt (N : ℝ) :=
        le_mul_of_one_le_right hCnn (Real.one_le_sqrt.mpr hN1)

theorem main_term_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β : ℝ), 1 ≤ N → |β| ≤ 1 / 2 →
      ‖LC W N β 1 - smoothSum W N β‖ ≤ C * Real.sqrt (N : ℝ) := by
  exact D_main_term_poisson W hW hsupp

/-! ### Group E: trivial zeros -/

/-- Every trivial zero number n has real part at most -2n, in all three cases. -/
theorem E_trivialZero_re_le {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (n : ℕ) :
    (GoldbachR581.dirichletTrivialZero ψ n).re ≤ -(2 * (n : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]

/-- The logarithmic envelope at level N is a translate of the envelope at level one. -/
theorem E_envelope_translate (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) :
    hcos W 1 0 (s - Real.log (N : ℝ)) = W (Real.exp s / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hexp : Real.exp (s - Real.log (N : ℝ)) = Real.exp s / (N : ℝ) := by
    rw [Real.exp_sub, Real.exp_log hNpos]
  simp [hcos, hexp]

theorem E_norm_hcos_le (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β s : ℝ) :
    ‖hcos W N β s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ := by
  rw [E_envelope_translate W N hN s]
  unfold hcos
  rw [norm_mul]
  calc ‖W (Real.exp s / (N : ℝ))‖ * ‖Real.cos (2 * Real.pi * β * Real.exp s)‖
      ≤ ‖W (Real.exp s / (N : ℝ))‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    _ = ‖W (Real.exp s / (N : ℝ))‖ := mul_one _

theorem E_norm_hsin_le (W : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (β s : ℝ) :
    ‖hsin W N β s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ := by
  rw [E_envelope_translate W N hN s]
  unfold hsin
  rw [norm_mul]
  calc ‖W (Real.exp s / (N : ℝ))‖ * ‖Real.sin (2 * Real.pi * β * Real.exp s)‖
      ≤ ‖W (Real.exp s / (N : ℝ))‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
    _ = ‖W (Real.exp s / (N : ℝ))‖ := mul_one _

/-- The mass of a weight dominated by the translated envelope is at most the mass of the
envelope at level one, uniformly in N. -/
theorem E_integral_norm_le (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (h : ℝ → ℝ)
    (hh : ∀ s, ‖h s‖ ≤ ‖hcos W 1 0 (s - Real.log (N : ℝ))‖) :
    (∫ s : ℝ, ‖h s‖) ≤ ∫ v : ℝ, ‖hcos W 1 0 v‖ := by
  have hint : Integrable (hcos W 1 0) :=
    (continuous_hcos W hW 1 0).integrable_of_hasCompactSupport
      (hasCompactSupport_hcos W hsupp 1 le_rfl 0)
  have hint' : Integrable (fun s : ℝ => ‖hcos W 1 0 (s - Real.log (N : ℝ))‖) :=
    (hint.comp_sub_right (Real.log (N : ℝ))).norm
  calc (∫ s : ℝ, ‖h s‖) ≤ ∫ s : ℝ, ‖hcos W 1 0 (s - Real.log (N : ℝ))‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hint'
          (Filter.Eventually.of_forall hh)
    _ = ∫ v : ℝ, ‖hcos W 1 0 v‖ :=
        integral_sub_right_eq_self (fun v : ℝ => ‖hcos W 1 0 v‖) (Real.log (N : ℝ))

theorem trivSum_bound (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) (ψ : DirichletCharacter ℂ Q) (β : ℝ), 16 ≤ N →
      ‖trivSum ψ W N β‖ ≤ C := by
  have hM0 : 0 ≤ ∫ v : ℝ, ‖hcos W 1 0 v‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨4 * ∫ v : ℝ, ‖hcos W 1 0 v‖, by positivity, ?_⟩
  intro N Q ψ β hN
  set M := ∫ v : ℝ, ‖hcos W 1 0 v‖
  have hN1 : 1 ≤ N := by omega
  have hNr : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 ≤ Real.log ((N : ℝ) / 5) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hci : Integrable (hcos W N β) :=
    (continuous_hcos W hW N β).integrable_of_hasCompactSupport
      (hasCompactSupport_hcos W hsupp N hN1 β)
  have hsi : Integrable (hsin W N β) :=
    (continuous_hsin W hW N β).integrable_of_hasCompactSupport
      (hasCompactSupport_hsin W hsupp N hN1 β)
  have hcs : Function.support (hcos W N β) ⊆ Set.Ici (Real.log ((N : ℝ) / 5)) :=
    fun v hv => (tsupport_hcos_subset W hsupp N hN1 β (subset_tsupport _ hv)).1
  have hss : Function.support (hsin W N β) ⊆ Set.Ici (Real.log ((N : ℝ) / 5)) :=
    fun v hv => (tsupport_hsin_subset W hsupp N hN1 β (subset_tsupport _ hv)).1
  have hcM : (∫ s : ℝ, ‖hcos W N β s‖) ≤ M :=
    E_integral_norm_le W hW hsupp N _ (E_norm_hcos_le W N hN1 β)
  have hsM : (∫ s : ℝ, ‖hsin W N β s‖) ≤ M :=
    E_integral_norm_le W hW hsupp N _ (E_norm_hsin_le W N hN1 β)
  have hr : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hpt : ∀ n : ℕ, ‖LC W N β (GoldbachR581.dirichletTrivialZero ψ n)‖ ≤
      2 * M * (1 / 2 : ℝ) ^ n := by
    intro n
    have hz : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ -(2 * (n : ℝ)) :=
      E_trivialZero_re_le ψ n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hz0 : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ 0 := by linarith
    have hexp : Real.exp ((GoldbachR581.dirichletTrivialZero ψ n).re *
        Real.log ((N : ℝ) / 5)) ≤ (1 / 2 : ℝ) ^ n := by
      calc Real.exp ((GoldbachR581.dirichletTrivialZero ψ n).re * Real.log ((N : ℝ) / 5))
          ≤ Real.exp ((n : ℝ) * (-2)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr hz0)]
        _ = Real.exp (-2) ^ n := Real.exp_nat_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hr n
    have h1 := GoldbachR581.norm_laplaceTransform_le_of_re_nonpos hci hcs hz0
    have h2 := GoldbachR581.norm_laplaceTransform_le_of_re_nonpos hsi hss hz0
    have hE0 := Real.exp_nonneg ((GoldbachR581.dirichletTrivialZero ψ n).re *
      Real.log ((N : ℝ) / 5))
    calc ‖LC W N β (GoldbachR581.dirichletTrivialZero ψ n)‖
        ≤ ‖GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)‖ +
          ‖Complex.I * GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n)‖ := norm_add_le _ _
      _ = ‖GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)‖ +
          ‖GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ M * (1 / 2 : ℝ) ^ n + M * (1 / 2 : ℝ) ^ n := by
          have h1b := h1.trans (mul_le_mul hcM hexp hE0 hM0)
          have h2b := h2.trans (mul_le_mul hsM hexp hE0 hM0)
          linarith
      _ = 2 * M * (1 / 2 : ℝ) ^ n := by ring
  have hsum : HasSum (fun n : ℕ => 2 * M * (1 / 2 : ℝ) ^ n) (2 * M * 2) :=
    hasSum_geometric_two.mul_left (2 * M)
  have hfin := tsum_of_norm_bounded hsum hpt
  unfold trivSum
  linarith

end GIB.Harmonic
