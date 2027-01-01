import Mathlib

theorem Conjectures.EdgePublic.TypeiiEdgeMeasureHarmonics : (by
  classical
  exact (∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] (R M : ℝ) (Q : ℂ), 0 < R →
  let L := fun f : ℝ → ℂ =>
    (∫ θ in Set.Icc (0:ℝ) (2*Real.pi), f θ ∂μ) -
    (∫ θ in Set.Icc (0:ℝ) (2*Real.pi), f θ ∂ν)
  (∀ k : ℕ, L (fun θ => Complex.exp (Complex.I * k * (θ : ℂ))) =
    if k = 0 then -(M : ℂ) else if k = 1 then Q / (R : ℂ) else 0) →
  ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f (2*Real.pi) →
    L f = ∫ θ in (0:ℝ)..(2*Real.pi),
      ((-M / (2*Real.pi) + (Q.re * Real.cos θ + Q.im * Real.sin θ) / (Real.pi*R) : ℝ) : ℂ) * f θ)) := by
  intro μ ν hμ hν R M Q hR L hL f hf hp
  let T := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let : Fact (0 < T) := ⟨hT⟩
  let W := fun θ : ℝ =>
    ((-M / (2*Real.pi) + (Q.re * Real.cos θ + Q.im * Real.sin θ) / (Real.pi*R) : ℝ) : ℂ)
  have Wc : Continuous W := by unfold W; fun_prop
  let π₀ := (fun x : ℝ => (x : AddCircle T))
  have pc : Continuous π₀ := AddCircle.continuous_mk' T
  let E := fun k : ℤ => fun x : ℝ => fourier (T := T) k (π₀ x)
  have Ec (k : ℤ) : Continuous (E k) := (fourier k).continuous.comp pc
  have tc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have rc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have pic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ee (k : ℤ) (x : ℝ) : E k x = Complex.exp (Complex.I * k * (x:ℂ)) := by
    unfold E π₀
    rw [fourier_coe_apply]
    congr 1
    dsimp [T]
    push_cast
    field_simp
  have EI (k : ℤ) : (∫ x in (0:ℝ)..T, E k x) = if k = 0 then (T:ℂ) else 0 := by
    have g := fourierCoeff_eq_intervalIntegral (T := T) (fourier k) 0 0
    rw [fourierCoeff_fourier, Pi.single_apply] at g
    simp only [zero_add, neg_zero, fourier_zero, one_smul, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one] at g
    change (if 0 = k then (1:ℂ) else 0) = (1 / (T:ℂ)) * (∫ x in (0:ℝ)..T, E k x) at g
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      rw [ite_eq_left hk.symm] at g
      field_simp at g
      exact g.symm
    · rw [ite_eq_right hk]
      rw [ite_eq_right (Ne.symm hk)] at g
      field_simp at g
      simpa using g.symm
  let A₀ := -(M:ℂ)/(T:ℂ)
  let A₁ := Q/((R:ℂ)*T)
  let A₂ := starRingEnd ℂ Q/((R:ℂ)*T)
  have WW (x : ℝ) : W x = A₀ + A₁ * E (-1) x + A₂ * E 1 x := by
    have j : E 1 x = (Real.cos x:ℂ) + (Real.sin x:ℂ)*Complex.I := by
      rw [ee, Int.cast_one, mul_one, mul_comm, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    have jm : E (-1) x = (Real.cos x:ℂ) - (Real.sin x:ℂ)*Complex.I := by
      rw [show E (-1) x = starRingEnd ℂ (E 1 x) from fourier_neg]
      rw [j, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    have iden : Q * E (-1) x + starRingEnd ℂ Q * E 1 x =
        2*((Q.re:ℂ)*Real.cos x + (Q.im:ℂ)*Real.sin x) := by
      rw [j,jm]
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;> ring
    unfold W A₀ A₁ A₂ T
    push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← show Q * E (-1) x / 2 + starRingEnd ℂ Q * E 1 x / 2 =
        (Q.re:ℂ)*Real.cos x + (Q.im:ℂ)*Real.sin x from by rw [← add_div, iden];ring]
    ring
  have WE (k : ℤ) : (∫ x in (0:ℝ)..T, W x * E k x) =
      A₀ * (if k = 0 then (T:ℂ) else 0) +
      A₁ * (if k = 1 then (T:ℂ) else 0) +
      A₂ * (if k = -1 then (T:ℂ) else 0) := by
    have eq : (fun x => W x * E k x) =
        (fun x => A₀ * E k x + A₁ * E (-1+k) x + A₂ * E (1+k) x) := by
      funext x
      rw [WW]
      unfold E
      rw [fourier_add, fourier_add]
      ring
    have int (m : ℤ) (b : ℂ) : IntervalIntegrable (fun x => b * E m x) MeasureTheory.volume 0 T :=
      (continuous_const.mul (Ec m)).intervalIntegrable _ _
    rw [eq, intervalIntegral.integral_add ((int k A₀).add (int _ A₁)) (int _ A₂),
        intervalIntegral.integral_add (int k A₀) (int _ A₁)]
    simp only [intervalIntegral.integral_const_mul, EI,
      show -1+k = 0 ↔ k = 1 by omega, show 1+k = 0 ↔ k = -1 by omega]
  have basis (k : ℤ) : L (E k) = ∫ x in (0:ℝ)..T, W x * E k x := by
    rw [WE]
    have nat (m : ℕ) : L (E m) = if m = 0 then -(M:ℂ) else if m = 1 then Q/(R:ℂ) else 0 := by
      rw [show E (m:ℤ) = (fun x : ℝ => Complex.exp (Complex.I * (m:ℂ) * x)) by
            funext x; rw [ee];push_cast;rfl]
      exact hL m
    by_cases hk : 0 ≤ k
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [nat]
      simp only [show (m:ℤ) = 0 ↔ m = 0 by omega, show (m:ℤ) = 1 ↔ m = 1 by omega,
        ite_eq_right (show (m:ℤ) ≠ -1 by omega)]
      by_cases mz : m = 0
      · simp [mz, A₀, tc]
      by_cases mo : m = 1
      · simp [mo, A₁]; field_simp
      · simp [mz,mo]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have ln : L (E k) = starRingEnd ℂ (L (E m)) := by
        have fn : E k = (fun x => starRingEnd ℂ (E (m:ℤ) x)) := by
          funext x
          rw [show k = -(m:ℤ) by omega]
          exact fourier_neg
        rw [fn]
        unfold L
        rw [integral_conj, integral_conj, map_sub]
      rw [ln,nat,ite_eq_right (show m ≠ 0 by omega),ite_eq_right (show k ≠ 0 by omega),
        ite_eq_right (show k ≠ 1 by omega)]
      by_cases mo : m = 1
      · rw [ite_eq_left mo, ite_eq_left (show k = -1 by omega)]
        simp [A₂]; field_simp
      · simp [mo, show k ≠ -1 by omega]
  have cont (m : MeasureTheory.Measure ℝ) (g : ℝ → ℂ)
      (gc : Continuous g) (gi : MeasureTheory.Integrable g m) :
      Continuous (fun b : C(AddCircle T, ℂ) => ∫ x, g x * b (π₀ x) ∂m) := by
    rw [continuous_iff_continuousAt]
    intro b
    apply MeasureTheory.continuousAt_of_dominated (bound := fun x => ‖g x‖ * (‖b‖ + 1))
    · exact Filter.Eventually.of_forall fun z => (gc.mul (z.continuous.comp pc)).aestronglyMeasurable
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith))] with z hz
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((z.norm_coe_le_norm _).trans (le_of_lt hz)) (norm_nonneg _)
    · exact gi.norm.mul_const _
    · exact Filter.Eventually.of_forall fun x =>
        (continuous_const.mul (continuous_eval_const (π₀ x))).continuousAt
  have cL (m : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure m] :
      Continuous (fun b : C(AddCircle T, ℂ) => ∫ x in Set.Icc (0:ℝ) T, b (π₀ x) ∂m) := by
    simpa only [one_mul] using cont (m.restrict (Set.Icc (0:ℝ) T)) (fun _ => (1:ℂ))
      continuous_const (MeasureTheory.integrable_const _)
  let D := fun b : C(AddCircle T, ℂ) =>
    L (fun x => b (π₀ x)) = ∫ x in (0:ℝ)..T, W x * b (π₀ x)
  have closed : IsClosed {b | D b} := by
    refine isClosed_eq ((cL μ).sub (cL ν)) ?_
    simp only [intervalIntegral.integral_of_le hT.le]
    exact cont (MeasureTheory.volume.restrict (Set.Ioc 0 T)) W Wc Wc.integrableOn_Ioc
  have span : (↑(Submodule.span ℂ (Set.range (fourier (T:=T)))) : Set C(AddCircle T, ℂ))
      ⊆ {b | D b} := by
    intro b hb
    change D b
    refine Submodule.span_induction (p := fun b _ => D b) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨k,rfl⟩
      exact basis k
    · simp [D, L]
    · intro u v _ _ hu hv
      have cu : Continuous (fun x => u (π₀ x)) := u.continuous.comp pc
      have cv : Continuous (fun x => v (π₀ x)) := v.continuous.comp pc
      have i1 : IntervalIntegrable (fun x => W x * u (π₀ x)) MeasureTheory.volume 0 T :=
        (Wc.mul cu).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x => W x * v (π₀ x)) MeasureTheory.volume 0 T :=
        (Wc.mul cv).intervalIntegrable _ _
      unfold D L at hu hv ⊢
      simp only [ContinuousMap.add_apply, mul_add]
      rw [MeasureTheory.integral_add (cu.integrableOn_Icc (μ := μ)) (cv.integrableOn_Icc (μ := μ)),
          MeasureTheory.integral_add (cu.integrableOn_Icc (μ := ν)) (cv.integrableOn_Icc (μ := ν)),
          intervalIntegral.integral_add i1 i2,
          ← hu, ← hv]
      ring
    · intro c u _ hu
      unfold D L at hu ⊢
      simp only [ContinuousMap.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
      rw [← mul_sub,hu,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring
  have hd (b : C(AddCircle T, ℂ)) : D b := by
    apply closure_minimal span closed
    rw [←Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  have cl : Continuous hp.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.mpr
    exact hf
  exact hd ⟨hp.lift, cl⟩
