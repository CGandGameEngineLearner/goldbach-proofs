import Conjectures.TriangleLogSaving.Gi03.HWeights

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Basic facts on the weights and on LC (proved), then Group C: the explicit formula -/

/-- Support of the logarithmic envelope v -> W (exp v / N). -/
theorem logEnvelope_support (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {v : ℝ}
    (hv : W (Real.exp v / (N : ℝ)) ≠ 0) :
    v ∈ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmem := hsupp (Function.mem_support.mpr hv)
  have h1 : (N : ℝ) / 5 ≤ Real.exp v := by
    have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  have h2 : Real.exp v ≤ 4 * (N : ℝ) / 5 := by
    have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith
  constructor
  · have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (Real.exp_pos v) h2
    rwa [Real.log_exp] at h

theorem tsupport_hcos_subset (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    tsupport (hcos W N β) ⊆ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  refine logEnvelope_support W hsupp N hN (fun h0 => hv ?_)
  simp [hcos, h0]

theorem tsupport_hsin_subset (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    tsupport (hsin W N β) ⊆ Set.Icc (Real.log ((N : ℝ) / 5)) (Real.log (4 * (N : ℝ) / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  refine logEnvelope_support W hsupp N hN (fun h0 => hv ?_)
  simp [hsin, h0]

theorem continuous_hcos (W : ℝ → ℝ) (hW : Continuous W) (N : ℕ) (β : ℝ) :
    Continuous (hcos W N β) := by
  unfold hcos
  fun_prop

theorem continuous_hsin (W : ℝ → ℝ) (hW : Continuous W) (N : ℕ) (β : ℝ) :
    Continuous (hsin W N β) := by
  unfold hsin
  fun_prop

theorem hasCompactSupport_hcos (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (hcos W N β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_hcos_subset W hsupp N hN β)

theorem hasCompactSupport_hsin (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    HasCompactSupport (hsin W N β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_hsin_subset W hsupp N hN β)

/-- LC as a single Laplace integral of the complex weight. -/
theorem LC_eq_laplace_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    (z : ℂ) :
    LC W N β z = ∫ s : ℝ, ((W (Real.exp s / (N : ℝ)) : ℝ) : ℂ) * ee (β * Real.exp s) *
      Complex.exp (z * (s : ℂ)) := by
  have hci : Integrable (fun s : ℝ => ((hcos W N β s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := continuous_hcos W hW N β
      fun_prop
    · exact ((hasCompactSupport_hcos W hsupp N hN β).comp_left Complex.ofReal_zero).mul_right
  have hsi : Integrable (fun s : ℝ => ((hsin W N β s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := continuous_hsin W hW N β
      fun_prop
    · exact ((hasCompactSupport_hsin W hsupp N hN β).comp_left Complex.ofReal_zero).mul_right
  unfold LC GoldbachR581.laplaceTransform
  rw [← integral_const_mul, ← integral_add hci (hsi.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  simp only [hcos, hsin, ee]
  have hr : 2 * Real.pi * (β * Real.exp s) = 2 * Real.pi * β * Real.exp s := by ring
  rw [hr, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring


/-- Mellin form of LC (substitution x = exp v). -/
theorem LC_eq_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β : ℝ)
    (z : ℂ) :
    LC W N β z = ∫ x in Set.Ioi (0 : ℝ),
      ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) * (x : ℂ) ^ (z - 1) := by
  rw [LC_eq_laplace_integral W hW hsupp N hN β z,
    ← integral_comp_exp (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) *
      (x : ℂ) ^ (z - 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  have hpow : ((Real.exp s : ℝ) : ℂ) ^ (z - 1) = Complex.exp ((z - 1) * (s : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    ring_nf
  simp only [Complex.real_smul]
  rw [hpow, Complex.ofReal_exp]
  have hexp : Complex.exp (z * (s : ℂ)) = Complex.exp (s : ℂ) * Complex.exp ((z - 1) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Scaled form on the critical line (translation v -> v + log N in the Laplace integral). -/
theorem LC_critical_line_eq (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β γ : ℝ) :
    LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        ∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  rw [LC_eq_laplace_integral W hW hsupp N hN β _,
    ← integral_add_right_eq_self (fun s : ℝ => ((W (Real.exp s / (N : ℝ)) : ℝ) : ℂ) *
      ee (β * Real.exp s) * Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) * (s : ℂ)))
      (Real.log (N : ℝ)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  have hexp : Real.exp (v + Real.log (N : ℝ)) = Real.exp v * (N : ℝ) := by
    rw [Real.exp_add, Real.exp_log hNpos]
  have hdiv : Real.exp v * (N : ℝ) / (N : ℝ) = Real.exp v := by
    field_simp
  have hcpow : ((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero hNne, Complex.ofReal_log hNpos.le]
  simp only [hexp, hdiv, hcpow, ee]
  have key : Complex.exp (((2 * Real.pi * (β * (Real.exp v * (N : ℝ))) : ℝ) : ℂ) *
        Complex.I) *
      Complex.exp (((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((v + Real.log (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) *
        (Complex.exp ((v / 2 : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul (W (Real.exp v)) (Real.exp (v / 2)), Complex.ofReal_exp (v / 2)]
  rw [mul_assoc ((W (Real.exp v) : ℝ) : ℂ), key]
  ring

/-! Group C helpers. -/

theorem C_contDiff_hcos (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hcos W N β) := by
  have hW' : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  unfold hcos
  exact (hW'.comp (Real.contDiff_exp.div_const _)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_exp))

theorem C_contDiff_hsin (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W) (N : ℕ) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hsin W N β) := by
  have hW' : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  unfold hsin
  exact (hW'.comp (Real.contDiff_exp.div_const _)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul Real.contDiff_exp))

/-- Cubic vertical decay of the Laplace transform of a smooth compactly supported weight. -/
theorem C_cubicDecay {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {a b : ℝ}
    (hab : tsupport h ⊆ Set.Icc a b) : GoldbachR581.HasLaplaceCubicDecay h a b := by
  have h0 : 0 ≤ ∫ x : ℝ, ‖h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have h3 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 3 h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(∫ x : ℝ, ‖h x‖) + (∫ x : ℝ, ‖iteratedDeriv 3 h x‖), by linarith, fun z => ?_⟩
  have h1 := GoldbachR581.laplaceTransform_contour_bound hs hab 3 z
  have hpos : (0 : ℝ) < 1 + |z.im| ^ 3 := by positivity
  rw [le_div_iff₀ hpos]
  linarith [h1]

/-- The Mangoldt sum of a logarithmic weight with envelope W(exp v / N) is a finite sum. -/
theorem C_mangoldtSum_eq_finite (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ}
    (ψ : DirichletCharacter ℂ Q) (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℝ) :
    GoldbachR581.mangoldtSum ψ (fun v => W (Real.exp v / (N : ℝ)) * g (Real.exp v)) =
      Finset.sum (Finset.Icc 1 N) (fun n => ψ (n : ZMod Q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((W ((n : ℝ) / (N : ℝ)) * g (n : ℝ) : ℝ) : ℂ)) := by
  unfold GoldbachR581.mangoldtSum
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [Real.exp_log hnpos]
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have hnN : N < n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
      have hW0 : W ((n : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne
        have hmem := hsupp (Function.mem_support.mpr hne)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h1 := (div_le_iff₀ hNpos).mp hmem.2
        have h2 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hnN
        nlinarith
      simp only [Real.exp_log hnpos, hW0]
      simp

theorem C_ee_eq (t : ℝ) :
    ee t = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) := by
  unfold ee
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- The finite twisted sum as a combination of two Mangoldt sums with real weights. -/
theorem C_mangoldtExpSum_eq (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ}
    (ψ : DirichletCharacter ℂ Q) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    mangoldtExpSum ψ W N β = GoldbachR581.mangoldtSum ψ (hcos W N β) +
      Complex.I * GoldbachR581.mangoldtSum ψ (hsin W N β) := by
  have hc : hcos W N β = fun v => W (Real.exp v / (N : ℝ)) *
      (fun x : ℝ => Real.cos (2 * Real.pi * β * x)) (Real.exp v) := rfl
  have hs : hsin W N β = fun v => W (Real.exp v / (N : ℝ)) *
      (fun x : ℝ => Real.sin (2 * Real.pi * β * x)) (Real.exp v) := rfl
  rw [hc, hs,
    C_mangoldtSum_eq_finite W hsupp ψ N hN (fun x : ℝ => Real.cos (2 * Real.pi * β * x)),
    C_mangoldtSum_eq_finite W hsupp ψ N hN (fun x : ℝ => Real.sin (2 * Real.pi * β * x)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold mangoldtExpSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [C_ee_eq]
  have hr : 2 * Real.pi * ((n : ℝ) * β) = 2 * Real.pi * β * (n : ℝ) := by ring
  rw [hr]
  push_cast
  ring

/-- The exact explicit formula for the smooth twisted exponential sum, with the critical zeros
split at height T. -/
theorem mangoldtExpSum_eq_explicit (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive) (N : ℕ) (hN : 16 ≤ N) (β T : ℝ) :
    mangoldtExpSum ψ W N β =
      (if Q = 1 then LC W N β 1 else 0) - trivSum ψ W N β - zeroLow ψ W N T β -
        zeroHigh ψ W N T β := by
  have hN1 : 1 ≤ N := by omega
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < Real.log ((N : ℝ) / 5) := Real.log_pos (by linarith)
  have hab0 : Real.log ((N : ℝ) / 5) ≤ Real.log (4 * (N : ℝ) / 5) :=
    Real.log_le_log (by linarith) (by linarith)
  have hWc : Continuous W := (hW 0).continuous
  have hcc := continuous_hcos W hWc N β
  have hsc := continuous_hsin W hWc N β
  have hct := tsupport_hcos_subset W hsupp N hN1 β
  have hst := tsupport_hsin_subset W hsupp N hN1 β
  have hcd := C_cubicDecay (C_contDiff_hcos W hW N β) hct
  have hsd := C_cubicDecay (C_contDiff_hsin W hW N β) hst
  have ecos := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hcc hct hab0 hcd ha
  have esin := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hsc hst hab0 hsd ha
  -- trivial zeros
  have hTc := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hcc.integrable_of_hasCompactSupport (hasCompactSupport_hcos W hsupp N hN1 β))
    (subset_closure.trans (hct.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hTs := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hsc.integrable_of_hasCompactSupport (hasCompactSupport_hsin W hsupp N hN1 β))
    (subset_closure.trans (hst.trans Set.Icc_subset_Ici_self)) ha).of_norm
  have hT : trivSum ψ W N β =
      (∑' n, GoldbachR581.laplaceTransform (hcos W N β) (GoldbachR581.dirichletTrivialZero ψ n)) +
        Complex.I *
          ∑' n, GoldbachR581.laplaceTransform (hsin W N β)
            (GoldbachR581.dirichletTrivialZero ψ n) := by
    unfold trivSum LC
    rw [Summable.tsum_add hTc (hTs.mul_left _), tsum_mul_left]
  -- critical zeros
  have hZc := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hcd).of_norm
  have hZs := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hsd).of_norm
  have hterm : ∀ z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z =
      GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hcos W N β)) z +
      Complex.I * GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hsin W N β)) z := by
    intro z
    unfold GoldbachR581.dirichletCriticalZeroTerm LC
    split_ifs
    · ring
    · simp
  have hZ : Summable (fun z : ℂ => GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z) :=
    (hZc.add (hZs.mul_left Complex.I)).congr (fun z => (hterm z).symm)
  have hlow : Summable (fun z : ℂ =>
      if |z.im| ≤ T then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0) := by
    refine Summable.of_norm_bounded hZ.norm (fun z => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have hhigh : Summable (fun z : ℂ =>
      if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0) := by
    refine Summable.of_norm_bounded hZ.norm (fun z => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have hsplit : zeroLow ψ W N T β + zeroHigh ψ W N T β =
      (∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hcos W N β)) z) +
      Complex.I * ∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (hsin W N β)) z := by
    unfold zeroLow zeroHigh
    rw [← Summable.tsum_add hlow hhigh, ← tsum_mul_left,
      ← Summable.tsum_add hZc (hZs.mul_left _)]
    refine tsum_congr (fun z => ?_)
    rw [← hterm z]
    by_cases h : |z.im| ≤ T
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  have hmain : (if Q = 1 then LC W N β 1 else 0) =
      (if Q = 1 then GoldbachR581.laplaceTransform (hcos W N β) 1 else 0) +
        Complex.I * (if Q = 1 then GoldbachR581.laplaceTransform (hsin W N β) 1 else 0) := by
    split_ifs
    · rfl
    · simp
  rw [C_mangoldtExpSum_eq W hsupp ψ N hN1 β, ecos, esin, hT, hmain]
  linear_combination hsplit

end GIB.Harmonic
