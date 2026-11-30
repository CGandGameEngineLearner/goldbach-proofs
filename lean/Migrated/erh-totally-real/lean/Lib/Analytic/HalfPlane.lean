import Lib.Analytic.HeckeHalfPlane
import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth

/-!
# Half-plane nonvanishing (`Re s > 31 / 32`) and Borel–Carathéodory logarithmic-derivative bounds

This module proves half-plane nonvanishing `Re s > 31 / 32` and Borel–Carathéodory
logarithmic-derivative bounds directly from Cureton–Thorner (`Lib.Analytic.HeckeHalfPlane`,
wrapping `DedekindZetaZeroFree.heckeL_ne_zero`).

## Main results

* `New.LFunction_ne_zero_of_re_gt`, `New.LFunctionTrivChar₁_ne_zero_of_re_gt`: Mathlib's
  `DirichletCharacter.LFunction` (`χ ≠ 1 ∨ s ≠ 1`) and `DirichletCharacter.LFunctionTrivChar₁`
  have no zeros in `31 / 32 < s.re`, derived from
  `New.exists_entire_rayHeckeL_ne_zero_of_re_gt ℚ _ (New.normRayClassChar ℚ χ)`.
* `New.borel_caratheodory_norm_logDeriv_le`: unconditional Borel–Carathéodory bound
  `‖logDeriv g z‖ ≤ 2 * log M * R / (R - ‖z - c‖) ^ 2` for a nonvanishing holomorphic function `g`
  on `ball c R'` with `‖g / g c‖ ≤ M` on `closedBall c R` (`R < R'`).
* `New.norm_logDeriv_LFunction_le_of_two_le_re`, `New.norm_logDeriv_LFunctionTrivChar₁_le_of_two_le_re`:
  unconditional right-half-plane bounds for `2 ≤ s.re`.
* `New.norm_logDeriv_LFunction_le_of_re_ge`, `New.norm_logDeriv_LFunctionTrivChar₁_le_of_re_ge`:
  for every `σ₀ > 31 / 32`, uniform logarithmic-derivative bounds
  `≤ C * log (N * (|s.im| + 2) + 2)` on `σ₀ ≤ s.re`.
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter ArithmeticFunction
  Moebius vonMangoldt LSeries
open scoped Classical NumberField

namespace New

/-! ### Nonvanishing of `LFunction` and `LFunctionTrivChar₁` in `Re s > 31 / 32` from Cureton–Thorner -/

/-- Helper: `L` from `exists_entire_rayHeckeL_ne_zero_of_re_gt ℚ _ (normRayClassChar ℚ χ)` equals
`LFunctionTrivChar₁ N` when `χ = 1` and `χ.LFunction` when `χ ≠ 1`. -/
private lemma hecke_L_ne_zero_of_re_gt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (χ = 1 → ∀ s : ℂ, 31 / 32 < s.re → LFunctionTrivChar₁ N s ≠ 0) ∧
    (χ ≠ 1 → ∀ s : ℂ, 31 / 32 < s.re → χ.LFunction s ≠ 0) := by
  have hm : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨L, ⟨hL_diff, hL_eq⟩, hL_nz⟩ :=
    exists_entire_rayHeckeL_ne_zero_of_re_gt ℚ hm (normRayClassChar ℚ χ)
  have h_surj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x ↦ by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℚ) = (x : ℚ) :=
      IsIntegrallyClosed.isIntegral_iff.1 (NumberField.RingOfIntegers.isIntegral_coe x)
    exact ⟨z, Subtype.ext hz⟩
  have h_absNorm_span (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
    simp [↓Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have h_ideal_eq (I : Ideal (𝓞 ℚ)) : I = Ideal.span {(I.absNorm : 𝓞 ℚ)} := by
    let J : Ideal ℤ := I.comap (algebraMap ℤ (𝓞 ℚ))
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
    set k : ℕ := a.natAbs
    have hJ : J = Ideal.span {(k : ℤ)} := by
      rw [ha, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs a
    have hI_eq : I = Ideal.span {(k : 𝓞 ℚ)} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨z, rfl⟩ := h_surj x
        have hz : z ∈ J := hx
        rw [hJ, Ideal.mem_span_singleton] at hz
        obtain ⟨c, rfl⟩ := hz
        rw [Ideal.mem_span_singleton]
        exact ⟨algebraMap ℤ (𝓞 ℚ) c, by simp⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        have hk : (k : ℤ) ∈ J := by rw [hJ]; exact Ideal.subset_span rfl
        simpa [J, Ideal.mem_comap] using hk
    have hk_eq : I.absNorm = k := by rw [hI_eq, h_absNorm_span]
    rw [hk_eq, hI_eq]
  let e : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ≃ ℕ+ :=
    { toFun := fun I ↦ ⟨I.1.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 I.2)⟩
      invFun := fun n ↦ ⟨Ideal.span {(n.1 : 𝓞 ℚ)}, by
        intro h_bot
        have h0 : n.1 = 0 := by simpa [h_absNorm_span] using congrArg Ideal.absNorm h_bot
        exact n.2.ne' h0⟩
      left_inv := fun I ↦ Subtype.ext (h_ideal_eq I.1).symm
      right_inv := fun n ↦ Subtype.ext (h_absNorm_span n.1) }
  have h_prin_iff : (normRayClassChar ℚ χ).IsPrincipal ↔ χ = 1 := by
    rw [normRayClassChar_isPrincipal_iff]
    constructor
    · intro h
      ext u
      set n : ℕ := u.val.val + N
      have hn_pos : 0 < n := Nat.add_pos_right _ (NeZero.pos N)
      have hn_eq : (n : ZMod N) = (u : ZMod N) := by simp [n, ZMod.natCast_self]
      have hcop : N.Coprime n :=
        ((ZMod.isUnit_iff_coprime n N).1 (by rw [hn_eq]; exact u.isUnit)).symm
      have hne : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
        intro h_bot
        have h0 : n = 0 := by simpa [h_absNorm_span] using congrArg Ideal.absNorm h_bot
        omega
      have h1 := h (Ideal.span {(n : 𝓞 ℚ)}) hne (by rwa [h_absNorm_span])
      rw [h_absNorm_span, hn_eq] at h1
      simpa [MulChar.one_apply u.isUnit] using h1
    · rintro rfl I _ hcop
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime I.absNorm N).2 hcop.symm)
  have h_sum (z : ℂ) :
      ∑' I : Ideal (𝓞 ℚ), normRayClassChar ℚ χ I * (I.absNorm : ℂ) ^ (-z) =
        LSeries (fun n : ℕ ↦ χ n) z := by
    rw [tsum_rayClassChar_eq_tsum_ne_bot, ← Equiv.tsum_eq e.symm]
    have h_pnat : ∑' n : ℕ+, LSeries.term (fun n : ℕ ↦ χ n) z n = LSeries (fun n : ℕ ↦ χ n) z := by
      rw [LSeries, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
    rw [← h_pnat]
    refine tsum_congr fun n ↦ ?_
    change normRayClassChar ℚ χ (e.symm n).1 * ((e.symm n).1.absNorm : ℂ) ^ (-z) =
      LSeries.term (fun m : ℕ ↦ χ m) z n
    rw [normRayClassChar_apply, ite_eq_right (e.symm n).2]
    change χ (Ideal.absNorm (Ideal.span {(n.1 : 𝓞 ℚ)})) *
        (Ideal.absNorm (Ideal.span {(n.1 : 𝓞 ℚ)}) : ℂ) ^ (-z) =
      LSeries.term (fun m : ℕ ↦ χ m) z n
    rw [h_absNorm_span, cpow_neg]
    simp [LSeries.term, div_eq_mul_inv]
    rfl
  constructor
  · rintro rfl s hs
    have h_eq_right (z : ℂ) (hz : 1 < z.re) : L z = LFunctionTrivChar₁ N z := by
      have hz1 : z ≠ 1 := ne_of_apply_ne re hz.ne'
      rw [hL_eq z hz, h_sum z, ← (1 : DirichletCharacter ℂ N).LFunction_eq_LSeries hz, h_prin_iff,
        ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
    have h_eqOn : EqOn L (LFunctionTrivChar₁ N) univ :=
      (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
        (fun z _ ↦ (differentiable_LFunctionTrivChar₁ N).analyticAt z) isPreconnected_univ
        (mem_univ (2 : ℂ))
        (by
          filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
          exact h_eq_right z hz)
    rw [← h_eqOn (mem_univ s)]
    exact hL_nz s hs
  · intro hχ s hs
    have h_eq_right (z : ℂ) (hz : 1 < z.re) : L z = χ.LFunction z := by
      rw [hL_eq z hz, h_sum z, ← χ.LFunction_eq_LSeries hz, h_prin_iff, ite_eq_right hχ, one_mul]
    have h_eqOn : EqOn L χ.LFunction univ :=
      (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
        (fun z _ ↦ (differentiable_LFunction hχ).analyticAt z) isPreconnected_univ
        (mem_univ (2 : ℂ))
        (by
          filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
          exact h_eq_right z hz)
    rw [← h_eqOn (mem_univ s)]
    exact hL_nz s hs

/-- `DirichletCharacter.LFunctionTrivChar₁ N` has no zeros in `31 / 32 < s.re`. -/
lemma LFunctionTrivChar₁_ne_zero_of_re_gt (N : ℕ) [NeZero N] {s : ℂ} (hs : 31 / 32 < s.re) :
    LFunctionTrivChar₁ N s ≠ 0 :=
  (hecke_L_ne_zero_of_re_gt (1 : DirichletCharacter ℂ N)).1 rfl s hs

/-- Mathlib's `DirichletCharacter.LFunction χ` has no zeros in `31 / 32 < s.re` (away from the pole
at `s = 1` when `χ = 1`), directly from Cureton–Thorner. -/
lemma LFunction_ne_zero_of_re_gt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) (hs : 31 / 32 < s.re) : χ.LFunction s ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    have hs1 : s ≠ 1 := h.resolve_left (not_not.2 rfl)
    have h1 := LFunctionTrivChar₁_ne_zero_of_re_gt N hs
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1] at h1
    exact right_ne_zero_of_mul h1
  · exact (hecke_L_ne_zero_of_re_gt χ).2 hχ s hs

/-! ### Unconditional Borel–Carathéodory bound on open discs -/

/-- Every holomorphic function `h` on `ball c R'` admits a primitive `L` on `ball c R₁` for any
`0 < R₁ < R'`, with `L c = 0` and `HasDerivAt L (h z) z` for all `z ∈ ball c R₁`, constructed by
termwise integration of its Cauchy power series. -/
lemma exists_primitive_on_ball {h : ℂ → ℂ} {c : ℂ} {R₁ R' : ℝ} (hR₁ : 0 < R₁) (hR₁R' : R₁ < R')
    (hh_diff : DifferentiableOn ℂ h (ball c R')) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ ∀ z ∈ ball c R₁, HasDerivAt L (h z) z := by
  let R₁' : NNReal := ⟨R₁, hR₁.le⟩
  have hR₁'_pos : 0 < R₁' := hR₁
  have hh_cl : DiffContOnCl ℂ h (ball c (R₁' : ℝ)) :=
    (hh_diff.mono (closedBall_subset_ball hR₁R')).diffContOnCl_ball subset_rfl
  have hps : HasFPowerSeriesOnBall h (cauchyPowerSeries h c R₁') c R₁' :=
    hh_cl.hasFPowerSeriesOnBall hR₁'_pos
  let a (n : ℕ) : ℂ := cauchyPowerSeries h c R₁' n (fun _ ↦ 1)
  have h_sum (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < R₁) : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := by
    let r' : NNReal := ⟨r, hr_pos.le⟩
    have h_r_lt : (r' : ENNReal) < (cauchyPowerSeries h c R₁').radius :=
      (ENNReal.coe_lt_coe.2 (show r' < R₁' from hr_lt)).trans_le hps.r_le
    refine ((cauchyPowerSeries h c R₁').summable_norm_mul_pow h_r_lt).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have h1 : ‖a n‖ ≤ ‖cauchyPowerSeries h c R₁' n‖ := by
      have h_op := (cauchyPowerSeries h c R₁' n).le_opNorm (fun _ ↦ (1 : ℂ))
      simpa only [norm_one, Finset.prod_const_one, mul_one] using h_op
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le n)
  let f (n : ℕ) (z : ℂ) : ℂ := a n / (n + 1 : ℂ) * (z - c) ^ (n + 1)
  let f' (n : ℕ) (z : ℂ) : ℂ := a n * (z - c) ^ n
  refine ⟨fun z ↦ ∑' n : ℕ, f n z, by simp [f], fun z₀ hz₀ ↦ ?_⟩
  set r : ℝ := (‖z₀ - c‖ + R₁) / 2
  have hz₀_lt : ‖z₀ - c‖ < R₁ := mem_ball_iff_norm.1 hz₀
  have hr_gt : ‖z₀ - c‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < R₁ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg _).trans_lt hr_gt
  have h_sum_r : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := h_sum r hr_pos hr_lt
  have h_deriv_term (n : ℕ) (y : ℂ) : HasDerivAt (f n) (f' n y) y := by
    have h_pow : HasDerivAt (fun z : ℂ ↦ (z - c) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (y - c) ^ n) y := by
      simpa only [Nat.add_sub_cancel, mul_one] using ((hasDerivAt_id' y).sub_const c).fun_pow (n + 1)
    refine (h_pow.const_mul (a n / (n + 1 : ℂ))).congr_deriv ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp only [f']
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ hn]
  have h_tsum : HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, f n z) (∑' n : ℕ, f' n z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected h_sum_r isOpen_ball (convex_ball c r).isPreconnected
      (fun n y _ ↦ h_deriv_term n y)
      (fun n y hy ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 hy).le n) (norm_nonneg _))
      (mem_ball_self hr_pos) (by simp [f]) (mem_ball_iff_norm.2 hr_gt)
  have h_eq_h : ∑' n : ℕ, f' n z₀ = h z₀ := by
    have h_mem_emetric : z₀ - c ∈ Metric.eball 0 (R₁' : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₁).2 hz₀_lt
    have h_s := hps.hasSum h_mem_emetric
    rw [add_sub_cancel] at h_s
    have h_term_eq (n : ℕ) : cauchyPowerSeries h c R₁' n (fun _ ↦ z₀ - c) = f' n z₀ := by
      have : (fun _ : Fin n ↦ z₀ - c) = fun _ : Fin n ↦ (z₀ - c) • (1 : ℂ) := by ext; simp
      rw [this, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    simp_rw [h_term_eq] at h_s
    exact h_s.tsum_eq
  rwa [h_eq_h] at h_tsum

/-- A nonvanishing holomorphic function `g` on `ball c R'` admits a holomorphic logarithm `L` on
`ball c R₁` (for any `0 < R₁ < R'`) with `L c = 0`, `HasDerivAt L (logDeriv g z) z`, and
`g z = g c * exp (L z)`. -/
lemma exists_holomorphic_log_on_ball {g : ℂ → ℂ} {c : ℂ} {R₁ R' : ℝ}
    (hR₁ : 0 < R₁) (hR₁R' : R₁ < R')
    (hg_diff : DifferentiableOn ℂ g (ball c R')) (hg_ne : ∀ z ∈ ball c R', g z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧
      (∀ z ∈ ball c R₁, HasDerivAt L (logDeriv g z) z) ∧
      ∀ z ∈ ball c R₁, g z = g c * Complex.exp (L z) := by
  have hh_diff : DifferentiableOn ℂ (logDeriv g) (ball c R') := by
    have hg_an : AnalyticOnNhd ℂ g (ball c R') := hg_diff.analyticOnNhd isOpen_ball
    exact fun z hz ↦ ((hg_an z hz).deriv.div (hg_an z hz) (hg_ne z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨L, hL_zero, hL_deriv⟩ := exists_primitive_on_ball hR₁ hR₁R' hh_diff
  refine ⟨L, hL_zero, hL_deriv, fun z hz ↦ ?_⟩
  let G (w : ℂ) : ℂ := Complex.exp (-L w) * g w
  have hG_deriv (w : ℂ) (hw : w ∈ ball c R₁) : HasDerivAt G 0 w := by
    have hw' : w ∈ ball c R' := Metric.ball_subset_ball hR₁R'.le hw
    have h_exp : HasDerivAt (fun u ↦ Complex.exp (-L u))
        (Complex.exp (-L w) * (-logDeriv g w)) w := (hL_deriv w hw).neg.cexp
    have h_g : HasDerivAt g (deriv g w) w :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
    have h_mul := h_exp.fun_mul h_g
    have h_zero : Complex.exp (-L w) * -logDeriv g w * g w + Complex.exp (-L w) * deriv g w = 0 := by
      rw [logDeriv_apply]
      have hg_w : g w ≠ 0 := hg_ne w hw'
      field_simp [hg_w]
      ring
    rwa [h_zero] at h_mul
  have hG_eq : G z = G c :=
    (convex_ball c R₁).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hG_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hG_deriv w hw).hasFDerivAt.fderiv]
        simp)
      hz (mem_ball_self hR₁)
  have hGc : G c = g c := by simp [G, hL_zero]
  rw [hGc] at hG_eq
  calc g z = Complex.exp (L z) * G z := by
        simp only [G, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = g c * Complex.exp (L z) := by rw [hG_eq, mul_comm]

/-- **Borel–Carathéodory theorem for logarithmic derivatives (sharp constant `2`).** Suppose `g` is
holomorphic and nowhere vanishing on `ball c R'` with `0 < R < R'`, and `‖g w / g c‖ ≤ M` on
`closedBall c R` where `1 < M`. Then for every `z ∈ ball c R`,
`‖logDeriv g z‖ ≤ 2 * log M * R / (R - ‖z - c‖) ^ 2`. -/
theorem borel_caratheodory_norm_logDeriv_le {g : ℂ → ℂ} {c : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hM : 1 < M)
    (hg_diff : DifferentiableOn ℂ g (ball c R')) (hg_ne : ∀ w ∈ ball c R', g w ≠ 0)
    (hg_bound : ∀ w ∈ closedBall c R, ‖g w / g c‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball c R) :
    ‖logDeriv g z‖ ≤ 2 * Real.log M * R / (R - ‖z - c‖) ^ 2 := by
  set R₁ : ℝ := (R + R') / 2 with hR₁_def
  have hRR₁ : R < R₁ := by rw [hR₁_def]; linarith
  have hR₁R' : R₁ < R' := by rw [hR₁_def]; linarith
  obtain ⟨L, hLc, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_on_ball (hR.trans hRR₁) hR₁R' hg_diff hg_ne
  set A : ℝ := Real.log M
  have hA_pos : 0 < A := Real.log_pos hM
  have h_sub : closedBall c R ⊆ ball c R₁ := closedBall_subset_ball hRR₁
  have hL_re (w : ℂ) (hw : w ∈ closedBall c R) : (L w).re ≤ A := by
    have hw' : w ∈ ball c R₁ := h_sub hw
    have hgc : g c ≠ 0 := hg_ne c (mem_ball_self (hR.trans hRR'))
    have h_norm : rexp (L w).re = ‖g w / g c‖ := by
      rw [hL_exp w hw', mul_div_cancel_left₀ _ hgc, Complex.norm_exp]
    exact (Real.exp_le_exp.1 (h_norm.trans_le ((hg_bound w hw).trans_eq (Real.exp_log (by linarith)).symm)))
  have h_denom_ne (w : ℂ) (hw : w ∈ closedBall c R) : (2 * A : ℂ) - L w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at this
    linarith [hL_re w hw]
  let ψ (w : ℂ) : ℂ := L w / (2 * A - L w)
  have hψ_le_one (w : ℂ) (hw : w ∈ closedBall c R) : ‖ψ w‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (h_denom_ne w hw)),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      mul_zero, sub_zero]
    nlinarith only [hL_re w hw, hA_pos]
  have hψ_diff : DifferentiableOn ℂ ψ (closedBall c R) := fun w hw ↦
    ((hL_deriv w (h_sub hw)).differentiableAt.div
      ((differentiableAt_const _).sub (hL_deriv w (h_sub hw)).differentiableAt)
      (h_denom_ne w hw)).differentiableWithinAt
  have hψ_c : ψ c = 0 := by simp [ψ, hLc]
  have h_schwarz (w : ℂ) (hw : w ∈ closedBall c R) : ‖ψ w‖ ≤ ‖w - c‖ / R := by
    by_cases hwc : w = c
    · simp [hwc, hψ_c]
    have h_dslope_diff : DiffContOnCl ℂ (dslope ψ c) (ball c R) := by
      have h_dslope_on : DifferentiableOn ℂ (dslope ψ c) (ball c R) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).2
          (hψ_diff.mono ball_subset_closedBall)
      have h_cont_cl : ContinuousOn (dslope ψ c) (closedBall c R) := by
        intro u hu
        by_cases huc : u = c
        · subst huc
          exact (h_dslope_on.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt.continuousWithinAt
        · have h_eq : dslope ψ c =ᶠ[𝓝[closedBall c R] u] fun v ↦ (v - c)⁻¹ * (ψ v - ψ c) := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds huc)] with v hv
            rw [dslope_of_ne _ hv, slope_def_module, smul_eq_mul]
          refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h_eq
            (by rw [dslope_of_ne _ huc, slope_def_module, smul_eq_mul])
          exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.2 huc)).mul
            ((hψ_diff.continuousOn u hu).sub continuousWithinAt_const)
      refine ⟨h_dslope_on, ?_⟩
      rwa [closure_ball c hR.ne']
    have h_sphere : ∀ u ∈ sphere c R, ‖dslope ψ c u‖ ≤ 1 / R := by
      intro u hu
      have hu_norm : ‖u - c‖ = R := mem_sphere_iff_norm.1 hu
      have hu_ne : u ≠ c := sub_ne_zero.1 (by rw [← norm_ne_zero_iff, hu_norm]; exact hR.ne')
      rw [dslope_of_ne _ hu_ne, slope_def_field, hψ_c, sub_zero, norm_div, hu_norm]
      exact div_le_div_of_nonneg_right (hψ_le_one u (sphere_subset_closedBall hu)) hR.le
    have h_max : ‖dslope ψ c w‖ ≤ 1 / R := by
      by_cases hw_ball : w ∈ ball c R
      · exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_dslope_diff
          (fun u hu ↦ h_sphere u (by rwa [frontier_ball c hR.ne'] at hu))
          (subset_closure hw_ball)
      · have hw_sph : w ∈ sphere c R := by
          rw [mem_sphere_iff_norm]
          exact le_antisymm (mem_closedBall_iff_norm.1 hw)
            (not_lt.1 (by rwa [mem_ball_iff_norm] at hw_ball))
        exact h_sphere w hw_sph
    rw [dslope_of_ne _ hwc, slope_def_field, hψ_c, sub_zero, norm_div] at h_max
    have hwc_pos : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
    rw [div_le_iff₀ hwc_pos] at h_max
    exact h_max.trans_eq (by ring)
  set r : ℝ := ‖z - c‖
  have hr_lt : r < R := mem_ball_iff_norm.1 hz
  have hRr_pos : 0 < R - r := sub_pos.2 hr_lt
  -- Möbius Schwarz–Pick on `ψ : closedBall c R → closedBall 0 1` yields the sharp `2 A R / (R - r)²`.
  have h_mobius (v ζ : ℂ) (hv : ‖v‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
      (1 : ℂ) + starRingEnd ℂ v * ζ ≠ 0 ∧
      ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ ≤ 1 ∧
      (‖ζ‖ < 1 → ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ < 1) := by
    have h_prod : ‖starRingEnd ℂ v * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hv
    have h_den : (1 : ℂ) + starRingEnd ℂ v * ζ ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = ‖starRingEnd ℂ v * ζ‖ := by
        simpa [eq_neg_of_add_eq_zero_left h0] using (norm_one (α := ℂ)).symm
      linarith
    have h_diff_sq : ‖(1 : ℂ) + starRingEnd ℂ v * ζ‖ ^ 2 - ‖ζ + v‖ ^ 2 =
        (1 - ‖v‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im,
        conj_re, conj_im]
      ring
    have hv_sq : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hζ_sq : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have h_le : ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 h_den),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      nlinarith [h_diff_sq, hv_sq, hζ_sq]
    refine ⟨h_den, h_le, fun hζ_lt ↦ ?_⟩
    rw [norm_div, div_lt_one (norm_pos_iff.2 h_den),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hζ_sq_pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    nlinarith [h_diff_sq, hv_sq, hζ_sq_pos]
  let u : ℂ := (z - c) / (R : ℂ)
  have hu_norm : ‖u‖ = r / R := by
    simp [u, Complex.norm_real, Real.norm_of_nonneg hR.le, r]
  have hu_lt : ‖u‖ < 1 := by rw [hu_norm]; exact (div_lt_one hR).2 hr_lt
  let a : ℂ := ψ z
  have ha_le : ‖a‖ ≤ r / R := h_schwarz z (ball_subset_closedBall hz)
  have ha_lt : ‖a‖ < 1 := ha_le.trans_lt ((div_lt_one hR).2 hr_lt)
  let m_u (ζ : ℂ) : ℂ := (ζ + u) / (1 + starRingEnd ℂ u * ζ)
  let m_a (w : ℂ) : ℂ := (w + -a) / (1 + starRingEnd ℂ (-a) * w)
  let F (ζ : ℂ) : ℂ := m_a (ψ (c + (R : ℂ) * m_u ζ))
  have hm_u_mem_closed (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
      c + (R : ℂ) * m_u ζ ∈ closedBall c R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa using mem_closedBall_iff_norm.1 hζ
    exact (mul_le_mul_of_nonneg_left (h_mobius u ζ hu_lt hζ1).2.1 hR.le).trans_eq (mul_one R)
  have hm_u_mem_ball (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      c + (R : ℂ) * m_u ζ ∈ ball c R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hζ1 : ‖ζ‖ < 1 := by simpa using mem_ball_iff_norm.1 hζ
    exact (mul_lt_mul_of_pos_left ((h_mobius u ζ hu_lt hζ1.le).2.2 hζ1) hR).trans_eq (mul_one R)
  have hF_norm (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) : ‖F ζ‖ ≤ 1 :=
    (h_mobius (-a) (ψ (c + (R : ℂ) * m_u ζ)) (by simpa using ha_lt)
      (hψ_le_one _ (hm_u_mem_closed ζ hζ))).2.1
  have hm_u_diff : DifferentiableOn ℂ m_u (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    ((differentiableAt_id.add (differentiableAt_const u)).div
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id))
      (h_mobius u ζ hu_lt (by simpa using mem_closedBall_iff_norm.1 hζ)).1).differentiableWithinAt
  have hm_a_diff : DifferentiableOn ℂ m_a (closedBall (0 : ℂ) 1) := fun w hw ↦
    ((differentiableAt_id.add (differentiableAt_const (-a))).div
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id))
      (h_mobius (-a) w (by simpa using ha_lt)
        (by simpa using mem_closedBall_iff_norm.1 hw)).1).differentiableWithinAt
  have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    have h1 : ContinuousOn (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ) (closedBall 0 1) :=
      continuousOn_const.add (continuousOn_const.mul hm_u_diff.continuousOn)
    have h2 : ContinuousOn (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ)) (closedBall 0 1) :=
      hψ_diff.continuousOn.comp h1 hm_u_mem_closed
    have h3 : ContinuousOn F (closedBall 0 1) :=
      hm_a_diff.continuousOn.comp h2 fun ζ hζ ↦ by
        simpa [mem_closedBall_iff_norm] using hψ_le_one _ (hm_u_mem_closed ζ hζ)
    have h_on : DifferentiableOn ℂ F (ball 0 1) := by
      have h_lin : DifferentiableOn ℂ (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ) (ball 0 1) :=
        (differentiableOn_const c).add ((differentiableOn_const _).mul
          (hm_u_diff.mono ball_subset_closedBall))
      have h_mid : DifferentiableOn ℂ (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ)) (ball 0 1) :=
        (hψ_diff.mono ball_subset_closedBall).comp h_lin hm_u_mem_ball
      exact hm_a_diff.comp h_mid fun ζ hζ ↦ by
        simpa [mem_closedBall_iff_norm] using
          hψ_le_one _ (ball_subset_closedBall (hm_u_mem_ball ζ hζ))
    exact ⟨h_on, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have hF_deriv_le : ‖deriv F 0‖ ≤ 1 := by
    simpa only [div_one] using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hF_diff
      fun ζ hζ ↦ hF_norm ζ (sphere_subset_closedBall hζ)
  have hm_u0 : c + (R : ℂ) * m_u 0 = z := by
    simp [m_u, u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  have h_dm_u : HasDerivAt m_u ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ + u) 1 0 := by simpa using (hasDerivAt_id (0 : ℂ)).add_const u
    have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 : ℂ) + starRingEnd ℂ u * ζ) (starRingEnd ℂ u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ u)).const_add 1
    have h3 := h1.div h2 (by simp)
    refine h3.congr_deriv ?_
    have hcu : u * starRingEnd ℂ u = (‖u‖ ^ 2 : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [hcu]
  have h_dm_a : HasDerivAt m_a (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹) a := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w + -a) 1 a := by simpa using (hasDerivAt_id a).add_const (-a)
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + starRingEnd ℂ (-a) * w) (starRingEnd ℂ (-a)) a := by
      simpa using ((hasDerivAt_id a).const_mul (starRingEnd ℂ (-a))).const_add 1
    have hca : (1 : ℂ) + starRingEnd ℂ (-a) * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow]
      ring
    have hca_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by nlinarith [norm_nonneg a])
    have h3 := h1.div h2 (by rw [hca]; exact hca_ne)
    refine h3.congr_deriv ?_
    rw [hca]
    field_simp [hca_ne]
    ring
  have hψ_at_z : HasDerivAt ψ (deriv ψ z) z :=
    ((hψ_diff.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h_dF : HasDerivAt F
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ * (deriv ψ z * ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)))) 0 := by
    have h_inner : HasDerivAt (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ)
        ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)) 0 := (h_dm_u.const_mul (R : ℂ)).const_add c
    have hψ_at_z' : HasDerivAt ψ (deriv ψ z) (c + (R : ℂ) * m_u 0) := by rwa [hm_u0]
    have h_mid : HasDerivAt (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ))
        (deriv ψ z * ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ))) 0 := by
      simpa only [Function.comp_def] using hψ_at_z'.comp (0 : ℂ) h_inner
    have h_dm_a' : HasDerivAt m_a (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹) (ψ (c + (R : ℂ) * m_u 0)) := by
      simpa only [hm_u0, a] using h_dm_a
    simpa only [F, Function.comp_def] using h_dm_a'.comp (0 : ℂ) h_mid
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1u_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h_dψ_le : ‖deriv ψ z‖ ≤ (1 - ‖a‖ ^ 2) / (R * (1 - ‖u‖ ^ 2)) := by
    rw [h_dF.deriv, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h1a_pos.le, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg h1u_pos.le] at hF_deriv_le
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hF_deriv_le h1a_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1a_pos.ne', one_mul, mul_one] at this
    linarith
  -- Recover `deriv L z = 2 * A * deriv ψ z / (1 + a)²` from `L = 2 A ψ / (1 + ψ)` on `ball c R`.
  have h_one_add_ne (w : ℂ) (hw : w ∈ ball c R) : (1 : ℂ) + ψ w ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = ‖ψ w‖ := by
      simpa [eq_neg_of_add_eq_zero_left h0] using (norm_one (α := ℂ)).symm
    have h2 : ‖ψ w‖ < 1 := (h_schwarz w (ball_subset_closedBall hw)).trans_lt
      ((div_lt_one hR).2 (mem_ball_iff_norm.1 hw))
    linarith
  have hL_eq_on : L =ᶠ[𝓝 z] fun w ↦ 2 * (A : ℂ) * ψ w / (1 + ψ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h1 := h_one_add_ne w hw
    have hd := h_denom_ne w (ball_subset_closedBall hw)
    rw [eq_div_iff h1]
    dsimp only [ψ]
    field_simp [hd]
    ring
  have h_dL : HasDerivAt L (2 * (A : ℂ) * deriv ψ z / (1 + a) ^ 2) z := by
    have h_num : HasDerivAt (fun w ↦ 2 * (A : ℂ) * ψ w) (2 * (A : ℂ) * deriv ψ z) z :=
      hψ_at_z.const_mul (2 * (A : ℂ))
    have h_den : HasDerivAt (fun w ↦ (1 : ℂ) + ψ w) (deriv ψ z) z := hψ_at_z.const_add 1
    have h_q := h_num.div h_den (h_one_add_ne z hz)
    refine (h_q.congr_of_eventuallyEq hL_eq_on).congr_deriv ?_
    have h1a : (1 : ℂ) + ψ z ≠ 0 := h_one_add_ne z hz
    dsimp only [a]
    field_simp [h1a]
    ring
  have h_logDeriv_eq : logDeriv g z = 2 * (A : ℂ) * deriv ψ z / (1 + a) ^ 2 := by
    rw [← (hL_deriv z (h_sub (ball_subset_closedBall hz))).deriv, h_dL.deriv]
  have h1a_sub_pos : 0 < 1 - ‖a‖ := sub_pos.2 ha_lt
  have h_norm_one_add : 1 - ‖a‖ ≤ ‖(1 : ℂ) + a‖ := by
    have h1 : 1 - ‖a‖ ≤ ‖(1 : ℂ) - (-a)‖ := by simpa using norm_sub_norm_le (1 : ℂ) (-a)
    rwa [sub_neg_eq_add] at h1
  have h_ratio_a : (1 + ‖a‖) / (1 - ‖a‖) ≤ (R + r) / (R - r) := by
    rw [div_le_div_iff₀ h1a_sub_pos hRr_pos]
    have har : ‖a‖ * R ≤ r := (le_div_iff₀ hR).1 ha_le
    nlinarith
  have h_u_denom : R * (1 - ‖u‖ ^ 2) = (R - r) * (R + r) / R := by
    rw [hu_norm]
    field_simp [hR.ne']
    ring
  calc ‖logDeriv g z‖
      = 2 * A * ‖deriv ψ z‖ / ‖(1 : ℂ) + a‖ ^ 2 := by
        rw [h_logDeriv_eq, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
    _ ≤ 2 * A * ((1 - ‖a‖ ^ 2) / (R * (1 - ‖u‖ ^ 2))) / (1 - ‖a‖) ^ 2 := by
        gcongr
    _ = 2 * A * R / ((R - r) * (R + r)) * ((1 + ‖a‖) / (1 - ‖a‖)) := by
        rw [h_u_denom]
        have hRpr : R + r ≠ 0 := by linarith [norm_nonneg (z - c)]
        field_simp [hR.ne', hRr_pos.ne', hRpr, h1a_sub_pos.ne']
        ring
    _ ≤ 2 * A * R / ((R - r) * (R + r)) * ((R + r) / (R - r)) := by
        have hRpr_pos : 0 < R + r := by linarith [norm_nonneg (z - c)]
        gcongr
    _ = 2 * A * R / (R - r) ^ 2 := by
        have hRpr : R + r ≠ 0 := by linarith [norm_nonneg (z - c)]
        field_simp [hRr_pos.ne', hRpr]

/-! ### Bounds on `LFunction` / `LFunctionTrivChar₁` at `Re s = 2` and `logDeriv` in `Re s ≥ σ₀ > 31 / 32` -/

/-- Elementary zeta tail bound: `∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ 1 + 1 / (σ - 1)` for `1 < σ`. -/
lemma tsum_one_div_nat_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ 1 + 1 / (σ - 1) := by
  have h_summable : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ σ := Real.summable_one_div_nat_rpow.2 hσ
  have h_nonneg : 0 ≤ σ * ZetaAsymptotics.termTSum σ :=
    mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
  have zeta_le : ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ ≤ 1 + 1 / (σ - 1) := by
    linarith [ZetaAsymptotics.zeta_limit_aux1 hσ]
  rw [h_summable.tsum_eq_zero_add]
  simpa [Real.zero_rpow (one_pos.trans hσ).ne'] using zeta_le

/-- On the half-plane `2 ≤ c.re`, `6 / π ^ 2 ≤ ‖χ.LFunction c‖` uniformly in `N` and `χ`. -/
lemma norm_LFunction_ge_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c : ℂ} (hc : 2 ≤ c.re) : 6 / Real.pi ^ 2 ≤ ‖χ.LFunction c‖ := by
  have hc_one : 1 < c.re := by linarith
  have h_inv_le : ‖LSeries (fun n : ℕ ↦ χ n * (μ n : ℂ)) c‖ ≤ Real.pi ^ 2 / 6 := by
    have h_term (n : ℕ) : ‖LSeries.term (fun m : ℕ ↦ χ m * (μ m : ℂ)) c n‖ ≤
        1 / (n : ℝ) ^ 2 := by
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · positivity
      · have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ c.re :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hc
        have h_num : ‖χ n * (μ n : ℂ)‖ ≤ 1 := by
          calc ‖χ n * (μ n : ℂ)‖ = ‖χ n‖ * ‖(μ n : ℂ)‖ := norm_mul _ _
            _ ≤ 1 * 1 := by
                gcongr
                · exact χ.norm_le_one n
                · rw [Complex.norm_intCast, ← Int.cast_abs]
                  exact_mod_cast abs_moebius_le_one
            _ = 1 := one_mul 1
        rw [← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat]
        exact div_le_div₀ zero_le_one h_num (by positivity) hpow
    exact tsum_of_norm_bounded hasSum_zeta_two h_term
  have h_mul_eq : LSeries (fun n : ℕ ↦ χ n) c * LSeries (fun n : ℕ ↦ χ n * (μ n : ℂ)) c = 1 :=
    DirichletCharacter.LSeries.mul_mu_eq_one χ hc_one
  rw [χ.LFunction_eq_LSeries hc_one]
  have h1 : (1 : ℝ) = ‖LSeries (fun n : ℕ ↦ χ n) c‖ *
      ‖LSeries (fun n : ℕ ↦ χ n * (μ n : ℂ)) c‖ := by
    rw [← norm_mul, h_mul_eq, norm_one]
  have h_prod : 1 ≤ ‖LSeries (fun n : ℕ ↦ χ n) c‖ * (Real.pi ^ 2 / 6) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_inv_le (norm_nonneg _)
  exact (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2 (by linarith)

/-- On the half-plane `2 ≤ c.re`, `6 / π ^ 2 * ‖c - 1‖ ≤ ‖LFunctionTrivChar₁ N c‖` uniformly in `N`. -/
lemma norm_LFunctionTrivChar₁_ge_half (N : ℕ) [NeZero N] {c : ℂ} (hc : 2 ≤ c.re) :
    6 / Real.pi ^ 2 * ‖c - 1‖ ≤ ‖DirichletCharacter.LFunctionTrivChar₁ N c‖ := by
  have hc_ne : c ≠ 1 := ne_of_apply_ne re (by linarith [one_re])
  have hL : 6 / Real.pi ^ 2 ≤ ‖(1 : DirichletCharacter ℂ N).LFunction c‖ := norm_LFunction_ge_half 1 hc
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hc_ne, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hL (norm_nonneg (c - 1))

/-- Sharp elementary bound on the von Mangoldt Dirichlet series at `s = 2`:
`∑' n : ℕ, Λ n / (n : ℝ) ^ 2 ≤ 3 / 4` (splitting prime powers into powers of `2`, `3`, and odd
integers `≥ 5` telescoped by MVT on `g(t) = (1 + log t) / t`). -/
lemma tsum_vonMangoldt_div_sq_le :
    Summable (fun n : ℕ ↦ vonMangoldt n / (n : ℝ) ^ 2) ∧
    ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ 2 ≤ 3 / 4 := by
  have h_sum_dom : Summable fun n : ℕ ↦ 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left 2
  have h_summ : Summable fun n : ℕ ↦ vonMangoldt n / (n : ℝ) ^ 2 := by
    refine h_sum_dom.of_nonneg_of_le (fun n ↦ div_nonneg vonMangoldt_nonneg (sq_nonneg _)) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have h_log : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hn_pos] at h1
        linarith
      calc vonMangoldt n / (n : ℝ) ^ 2
          ≤ Real.log n / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _)
        _ ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h_log (sq_nonneg _)
        _ = 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [mul_div_assoc]
            congr 1
            rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
              ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
            norm_num
  refine ⟨h_summ, le_of_tendsto h_summ.hasSum (Filter.Eventually.of_forall fun S ↦ ?_)⟩
  set S' : Finset ℕ := S.filter IsPrimePow
  have hS_eq : ∑ n ∈ S, vonMangoldt n / (n : ℝ) ^ 2 = ∑ n ∈ S', vonMangoldt n / (n : ℝ) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hn' ↦ ?_
    have hnp : ¬IsPrimePow n := fun hpp ↦ hn' (Finset.mem_filter.2 ⟨hn, hpp⟩)
    simp [vonMangoldt_eq_zero_iff.2 hnp]
  set S_even : Finset ℕ := S'.filter Even
  set S_odd : Finset ℕ := S'.filter (fun n ↦ ¬Even n)
  have hS'_split : ∑ n ∈ S', vonMangoldt n / (n : ℝ) ^ 2 =
      (∑ n ∈ S_even, vonMangoldt n / (n : ℝ) ^ 2) + ∑ n ∈ S_odd, vonMangoldt n / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S' Even]
  -- (1) Even prime powers are powers of `2`, summing to `< log 2 / 3`.
  set N : ℕ := S'.sup id + 2
  have h_even_sub : S_even ⊆ (Finset.Ico 1 N).image (fun k : ℕ ↦ 2 ^ k) := by
    intro n hn
    obtain ⟨hnS', hn_even⟩ := Finset.mem_filter.1 hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (Finset.mem_filter.1 hnS').2
    have hp2 : p = 2 := by
      have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.1 hn_even
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
    subst hp2
    have h_lt : k < N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ S'.sup id := Finset.le_sup (f := id) hnS'
      omega
    exact Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨hk, h_lt⟩, rfl⟩
  have h_even_sum : ∑ n ∈ S_even, vonMangoldt n / (n : ℝ) ^ 2 ≤ Real.log 2 / 3 := by
    have h_img : ∑ n ∈ (Finset.Ico 1 N).image (fun k : ℕ ↦ 2 ^ k), vonMangoldt n / (n : ℝ) ^ 2 =
        ∑ k ∈ Finset.Ico 1 N, Real.log 2 * (1 / 4 : ℝ) ^ k := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective le_rfl h)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
      rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime Nat.prime_two,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        one_div, inv_pow, div_eq_mul_inv]
    have h_geom : ∑ k ∈ Finset.Ico 1 N, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
      have h_shift : ∑ k ∈ Finset.Ico 1 N, (1 / 4 : ℝ) ^ k =
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range (N - 1), (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun a ha b hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
          fun k hk ↦ ?_
        rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Ico.1 hk).1]
      rw [h_shift, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have h_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (N - 1) := by positivity
      rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
      linarith
    calc ∑ n ∈ S_even, vonMangoldt n / (n : ℝ) ^ 2
        ≤ ∑ n ∈ (Finset.Ico 1 N).image (fun k : ℕ ↦ 2 ^ k), vonMangoldt n / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg h_even_sub fun _ _ _ ↦ div_nonneg vonMangoldt_nonneg (sq_nonneg _)
      _ = Real.log 2 * ∑ k ∈ Finset.Ico 1 N, (1 / 4 : ℝ) ^ k := by rw [h_img, ← Finset.mul_sum]
      _ ≤ Real.log 2 * (1 / 3) := mul_le_mul_of_nonneg_left h_geom (Real.log_nonneg one_le_two)
      _ = Real.log 2 / 3 := by ring
  -- (2) Odd prime powers: `3` gives `log 3 / 9`, and odd `n ≥ 5` telescope via `g(t) = (1 + log t)/t`.
  let g (t : ℝ) : ℝ := (1 + Real.log t) / t
  have hg_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt g (-Real.log t / t ^ 2) t := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 + Real.log x) t⁻¹ t := (Real.hasDerivAt_log ht.ne').const_add 1
    refine (hnum.div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
    field_simp [ht.ne']
    ring
  have hf_anti : AntitoneOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.Ici 2) := by
    have hf_deriv (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun x : ℝ ↦ Real.log x / x ^ 2) ((1 - 2 * Real.log t) / t ^ 3) t := by
      have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      refine ((Real.hasDerivAt_log ht.ne').div hden (pow_ne_zero 2 ht.ne')).congr_deriv ?_
      field_simp [ht.ne']
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (fun t ht ↦ (hf_deriv t (by linarith [Set.mem_Ici.1 ht])).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (by linarith [Set.mem_Ici.1 (interior_subset ht)])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht2 : (2 : ℝ) ≤ t := Set.mem_Ici.1 (interior_subset ht)
    rw [(hf_deriv t (by linarith)).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
    linarith [Real.log_two_gt_d9]
  have h_odd_term (k : ℕ) :
      Real.log (2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 5) ^ 2 ≤
        (1 / 2 : ℝ) * (g (2 * (k : ℝ) + 3) - g (2 * (k : ℝ) + 5)) := by
    set a : ℝ := 2 * (k : ℝ) + 3
    set b : ℝ := 2 * (k : ℝ) + 5
    have hab : a < b := by dsimp only [a, b]; linarith
    have ha2 : (2 : ℝ) ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -Real.log t / t ^ 2) hab
      (fun t ht ↦ (hg_deriv t (by linarith [ht.1, ha2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (by linarith [ht.1, ha2]))
    have h_diff : g a - g b = 2 * (Real.log c / c ^ 2) := by
      have hba : b - a = 2 := by dsimp only [a, b]; ring
      rw [hba] at hslope
      have h1 : g b - g a = (-Real.log c / c ^ 2) * 2 := (div_eq_iff two_ne_zero).1 hslope.symm
      linarith [show (-Real.log c / c ^ 2) * 2 = -(2 * (Real.log c / c ^ 2)) by ring]
    have hle : Real.log b / b ^ 2 ≤ Real.log c / c ^ 2 :=
      hf_anti (Set.mem_Ici.2 (by linarith [hc.1, ha2])) (Set.mem_Ici.2 (by linarith [ha2, hab])) hc.2.le
    linarith
  have h_odd5_sub : S_odd.erase 3 ⊆ (Finset.range N).image (fun k : ℕ ↦ 2 * k + 5) := by
    intro n hn
    have hn3 : n ≠ 3 := (Finset.mem_erase.1 hn).1
    obtain ⟨hnS', hn_odd⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_erase hn)
    have hpp : IsPrimePow n := (Finset.mem_filter.1 hnS').2
    have hn_ge2 : 2 ≤ n := hpp.two_le
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hn_odd
    have hm_ge2 : 2 ≤ m := by omega
    have hle : 2 * m + 1 ≤ S'.sup id := Finset.le_sup (f := id) hnS'
    exact Finset.mem_image.2 ⟨m - 2, Finset.mem_range.2 (by omega), by omega⟩
  have h_odd5_sum : ∑ n ∈ S_odd.erase 3, vonMangoldt n / (n : ℝ) ^ 2 ≤ (1 + Real.log 3) / 6 := by
    let oddMap : ℕ → ℕ := fun k ↦ 2 * k + 5
    have h_tele : ∑ k ∈ Finset.range N, (g (2 * (k : ℝ) + 3) - g (2 * ((k + 1 : ℕ) : ℝ) + 3)) =
        g 3 - g (2 * (N : ℝ) + 3) := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ g (2 * (k : ℝ) + 3)) N
    have hgN : 0 ≤ g (2 * (N : ℝ) + 3) := by
      dsimp only [g]
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) + 3) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      positivity
    calc ∑ n ∈ S_odd.erase 3, vonMangoldt n / (n : ℝ) ^ 2
        ≤ ∑ n ∈ (Finset.range N).image oddMap, vonMangoldt n / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg h_odd5_sub fun _ _ _ ↦ div_nonneg vonMangoldt_nonneg (sq_nonneg _)
      _ = ∑ k ∈ Finset.range N, vonMangoldt (oddMap k) / (oddMap k : ℝ) ^ 2 :=
          Finset.sum_image fun a _ b _ h ↦ by dsimp only [oddMap] at h; omega
      _ ≤ ∑ k ∈ Finset.range N, Real.log (2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 5) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            have hcast : ((oddMap k : ℕ) : ℝ) = 2 * (k : ℝ) + 5 := by dsimp only [oddMap]; push_cast; ring
            rw [hcast]
            exact div_le_div_of_nonneg_right (by rw [← hcast]; exact ArithmeticFunction.vonMangoldt_le_log)
              (sq_nonneg _)
      _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (g (2 * (k : ℝ) + 3) - g (2 * ((k + 1 : ℕ) : ℝ) + 3)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hnext : 2 * ((k + 1 : ℕ) : ℝ) + 3 = 2 * (k : ℝ) + 5 := by push_cast; ring
            rw [hnext]; exact h_odd_term k
      _ = (1 / 2 : ℝ) * (g 3 - g (2 * (N : ℝ) + 3)) := by rw [← Finset.mul_sum, h_tele]
      _ ≤ (1 / 2 : ℝ) * g 3 := by linarith only [hgN]
      _ = (1 + Real.log 3) / 6 := by simp only [g]; ring
  have h_odd_sum : ∑ n ∈ S_odd, vonMangoldt n / (n : ℝ) ^ 2 ≤
      Real.log 3 / 9 + (1 + Real.log 3) / 6 := by
    by_cases h3 : 3 ∈ S_odd
    · rw [← Finset.add_sum_erase S_odd _ h3, vonMangoldt_apply_prime Nat.prime_three, Nat.cast_ofNat]
      norm_num; linarith only [h_odd5_sum]
    · rw [← Finset.erase_eq_of_notMem h3]
      have hlog3 : 0 ≤ Real.log 3 / 9 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      linarith only [h_odd5_sum, hlog3]
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 ≤ 11 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.718 : ℝ) ≤ rexp 1 := by linarith only [Real.exp_one_gt_d9]
    have hpow : (3 : ℝ) ^ 10 ≤ (rexp (11 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul, show (10 : ℕ) * (11 / 10 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (3 : ℝ) ^ 10 ≤ (2.718 : ℝ) ^ 11 := by norm_num
        _ ≤ (rexp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he 11
    exact le_of_pow_le_pow_left₀ (by norm_num) (exp_nonneg _) hpow
  rw [hS_eq, hS'_split]
  linarith only [h_even_sum, h_odd_sum, hlog2, hlog3]

/-- Unconditional right-half-plane bound: `‖logDeriv χ.LFunction s‖ ≤ 3 / 4` for `2 ≤ s.re` and
every Dirichlet character `χ` (principal or nonprincipal). -/
lemma norm_logDeriv_LFunction_le_of_two_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖logDeriv χ.LFunction s‖ ≤ 3 / 4 := by
  have hs_one : 1 < s.re := by linarith
  have h_hasSum := LSeriesHasSum_mul_vonMangoldt (χ := χ) hs_one
  obtain ⟨h_summ, h_tsum⟩ := tsum_vonMangoldt_div_sq_le
  have h_term (n : ℕ) :
      ‖LSeries.term (fun m : ℕ ↦ χ m * (vonMangoldt m : ℂ)) s n‖ ≤ vonMangoldt n / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn]
    · have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
        ← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat]
      calc ‖χ n‖ * vonMangoldt n / (n : ℝ) ^ s.re
          ≤ 1 * vonMangoldt n / (n : ℝ) ^ (2 : ℝ) := by
            gcongr
            exact χ.norm_le_one n
        _ = vonMangoldt n / (n : ℝ) ^ (2 : ℝ) := by rw [one_mul]
  rw [← norm_neg, ← h_hasSum.LSeries_eq, LSeries]
  exact (tsum_of_norm_bounded h_summ.hasSum h_term).trans h_tsum

/-- Unconditional right-half-plane bound: `‖logDeriv (LFunctionTrivChar₁ N) s‖ ≤ 7 / 4` for
`2 ≤ s.re`. -/
lemma norm_logDeriv_LFunctionTrivChar₁_le_of_two_le_re (N : ℕ) [NeZero N] {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logDeriv (LFunctionTrivChar₁ N) s‖ ≤ 7 / 4 := by
  have h_pole : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [one_div, norm_inv]
    exact inv_le_one_of_one_le₀
      ((by rw [sub_re, one_re]; linarith : (1 : ℝ) ≤ (s - 1).re).trans (re_le_norm _))
  rw [logDeriv_LFunctionTrivChar₁_eq N (by linarith)]
  exact (norm_add_le _ _).trans (by linarith [norm_logDeriv_LFunction_le_of_two_le_re (1 : DirichletCharacter ℂ N) hs])

/-- **Uniform half-plane logarithmic-derivative bound on `DirichletCharacter.LFunction` (`χ ≠ 1`) and
`DirichletCharacter.LFunctionTrivChar₁` (`χ = 1`).** For every `σ₀ > 31 / 32`, there is `C > 0`
depending only on `σ₀` such that for all `N ≥ 1` and `s : ℂ` with `σ₀ ≤ s.re`:
* `LFunctionTrivChar₁ N s ≠ 0` and `‖logDeriv (LFunctionTrivChar₁ N) s‖ ≤ C * log (N * (|s.im| + 2) + 2)`;
* for every nonprincipal `χ : DirichletCharacter ℂ N` (`χ ≠ 1`), `χ.LFunction s ≠ 0` and
  `‖logDeriv χ.LFunction s‖ ≤ C * log (N * (|s.im| + 2) + 2)`. -/
theorem norm_logDeriv_LFunction_le_of_re_ge {σ₀ : ℝ} (hσ₀ : 31 / 32 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {s : ℂ}, σ₀ ≤ s.re →
      (LFunctionTrivChar₁ N s ≠ 0 ∧
        ‖logDeriv (LFunctionTrivChar₁ N) s‖ ≤ C * Real.log (N * (|s.im| + 2) + 2)) ∧
      ∀ (χ : DirichletCharacter ℂ N), χ ≠ 1 →
        χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * Real.log (N * (|s.im| + 2) + 2) := by
  set σ₁ : ℝ := min σ₀ 2
  have hσ₁ : 31 / 32 < σ₁ := lt_min hσ₀ (by norm_num)
  have hσ₁_le : σ₁ ≤ 2 := min_le_right _ _
  set R' : ℝ := 2 - 31 / 32 with hR'_def
  set R : ℝ := 2 - (σ₁ + 31 / 32) / 2 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hRR' : R < R' := by rw [hR_def, hR'_def]; linarith
  set δ : ℝ := (σ₁ - 31 / 32) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max ((7 / 4) / Real.log 2) (4 * R / δ ^ 2),
    lt_of_lt_of_le (div_pos (by norm_num) hlog2) (le_max_left _ _),
    fun {N} _ {s} hs ↦ ?_⟩
  have hN_one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  set A : ℝ := N * (|s.im| + 2) + 2
  have hA_ge : (4 : ℝ) ≤ A := by dsimp only [A]; nlinarith only [hN_one, abs_nonneg s.im]
  have h_log_ge : Real.log 2 ≤ Real.log A := Real.log_le_log two_pos (by linarith)
  have h_log_pos : 0 < Real.log A := hlog2.trans_le h_log_ge
  let c : ℂ := ⟨2, s.im⟩
  have hc_re : c.re = 2 := rfl
  have h_ball_re (w : ℂ) (hw : w ∈ ball c R') : 31 / 32 < w.re := by
    have h1 := (abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [sub_re, hc_re, hR'_def] at h1
    linarith [(abs_lt.1 h1).1]
  have h_bc_step {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
      (hg_ne : ∀ w : ℂ, 31 / 32 < w.re → g w ≠ 0)
      (hg_two : 2 ≤ s.re → ‖logDeriv g s‖ ≤ 7 / 4)
      (hg_ratio : ∀ w ∈ closedBall c R, ‖g w / g c‖ ≤ A ^ 2) :
      g s ≠ 0 ∧ ‖logDeriv g s‖ ≤ max ((7 / 4) / Real.log 2) (4 * R / δ ^ 2) * Real.log A := by
    refine ⟨hg_ne s (hσ₀.trans_le hs), ?_⟩
    by_cases hs2 : 2 ≤ s.re
    · exact (hg_two hs2).trans <|
        (div_mul_cancel₀ (7 / 4 : ℝ) hlog2.ne').symm.trans_le <|
        mul_le_mul (le_max_left _ _) h_log_ge hlog2.le (by positivity)
    push Not at hs2
    set M : ℝ := A ^ 2
    have hM_gt : 1 < M := one_lt_pow₀ (by linarith : (1 : ℝ) < A) (by norm_num)
    have hs_dist : ‖s - c‖ = 2 - s.re := by
      rw [show s - c = ((s.re - 2 : ℝ) : ℂ) from Complex.ext (by simp [c]) (by simp [c]),
        Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
    have hs_σ₁ : σ₁ ≤ s.re := (min_le_left _ _).trans hs
    have hs_mem : s ∈ ball c R := by rw [mem_ball_iff_norm, hs_dist]; linarith
    have h_gap : δ ≤ R - ‖s - c‖ := by rw [hs_dist]; linarith
    have h_bc : ‖logDeriv g s‖ ≤ 4 * R / δ ^ 2 * Real.log A := by
      have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
      calc ‖logDeriv g s‖ ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 :=
            borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt hg_diff.differentiableOn
              (fun w hw ↦ hg_ne w (h_ball_re w hw)) hg_ratio hs_mem
        _ ≤ 2 * Real.log M * R / δ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos)
              (pow_le_pow_left₀ hδ_pos.le h_gap 2)
        _ = 4 * R / δ ^ 2 * Real.log A := by
            simp only [M, Real.log_pow, Nat.cast_ofNat]; ring
    exact h_bc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h_log_pos.le)
  have hR_le : R ≤ 33 / 32 := by rw [hR_def]; linarith
  have h_six_pi2 : (3 / 5 : ℝ) ≤ 6 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    have hpi_lt : Real.pi < 3.15 := by linarith only [Real.pi_lt_d4]
    have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
      sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
    linarith
  have hc1_ge1 : (1 : ℝ) ≤ ‖c - 1‖ :=
    (by rw [sub_re, one_re, hc_re]; norm_num : (1 : ℝ) ≤ (c - 1).re).trans (re_le_norm _)
  have hc_le_two : ‖c‖ ≤ 2 * ‖c - 1‖ := by
    have hsq : ‖c‖ ^ 2 ≤ (2 * ‖c - 1‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [c]; nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hw_geom (w : ℂ) (hw : w ∈ closedBall c R) :
      0 < w.re ∧ 31 / 32 ≤ w.re ∧ ‖w‖ ≤ |s.im| + 97 / 32 ∧ ‖w‖ ≤ (97 / 32 : ℝ) * ‖c - 1‖ ∧
        ‖w - 1‖ ≤ |s.im| + 65 / 32 := by
    have hre : 31 / 32 ≤ w.re := (h_ball_re w (closedBall_subset_ball hRR' hw)).le
    have hw_sub : ‖w - c‖ ≤ 33 / 32 := (mem_closedBall_iff_norm.1 hw).trans hR_le
    have hc_norm : ‖c‖ ≤ 2 + |s.im| := by
      rw [show c = (2 : ℂ) + (s.im : ℂ) * I from Complex.ext (by simp [c]) (by simp [c])]
      exact (norm_add_le _ _).trans_eq (by simp)
    have hc1_norm : ‖c - 1‖ ≤ 1 + |s.im| := by
      rw [show c - 1 = (1 : ℂ) + (s.im : ℂ) * I from Complex.ext (by simp [c]; norm_num) (by simp [c])]
      exact (norm_add_le _ _).trans_eq (by simp)
    refine ⟨by linarith, hre, by linarith [norm_le_norm_sub_add w c], ?_, ?_⟩
    · have h1 := norm_le_norm_sub_add w c
      nlinarith
    · have h1 : ‖w - 1‖ ≤ ‖w - c‖ + ‖c - 1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - c) (c - 1)
      linarith
  have htot : (N.totient : ℝ) ≤ N := Nat.cast_le.2 (Nat.totient_le N)
  constructor
  · refine h_bc_step (differentiable_LFunctionTrivChar₁ N)
      (fun _ hw ↦ LFunctionTrivChar₁_ne_zero_of_re_gt N hw)
      (norm_logDeriv_LFunctionTrivChar₁_le_of_two_le_re N) fun w hw ↦ ?_
    obtain ⟨hw_pos, hw_re, _, hw_c1, hw1⟩ := hw_geom w hw
    have h_two_pow : (2 : ℝ) ^ (N.primeFactors.card - 1) ≤ N :=
      (two_pow_card_primeFactors_sub_one_le_sqrt (NeZero.ne N)).trans
        (by
          have hsq : (√(N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg N)]; nlinarith
          exact le_of_sq_le_sq hsq (Nat.cast_nonneg N))
    have hdiv_le : (2 : ℝ) ^ (N.primeFactors.card - 1) / w.re ≤ (32 / 31) * N := by
      rw [div_le_iff₀ hw_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hratio : (N.totient : ℝ) / N ≤ 1 := (div_le_one (by positivity)).2 htot
    have h_est : (N.totient : ℝ) / N + (2 : ℝ) ^ (N.primeFactors.card - 1) / w.re * ‖w - 1‖ ≤
        1 + (32 / 31) * N * (|s.im| + 65 / 32) := by
      have : (2 : ℝ) ^ (N.primeFactors.card - 1) / w.re * ‖w - 1‖ ≤ (32 / 31) * N * (|s.im| + 65 / 32) :=
        mul_le_mul hdiv_le hw1 (norm_nonneg _) (by positivity)
      linarith
    have h_num : ‖LFunctionTrivChar₁ N w‖ ≤
        ((97 / 32 : ℝ) * ‖c - 1‖) * (1 + (32 / 31) * N * (|s.im| + 65 / 32)) :=
      (norm_LFunctionTrivChar₁_le_linear N hw_pos).trans
        (mul_le_mul hw_c1 h_est (by positivity) (by positivity))
    have h_den : (3 / 5 : ℝ) * ‖c - 1‖ ≤ ‖LFunctionTrivChar₁ N c‖ :=
      (mul_le_mul_of_nonneg_right h_six_pi2 (norm_nonneg _)).trans
        (norm_LFunctionTrivChar₁_ge_half N hc_re.ge)
    have hc1_pos : 0 < ‖c - 1‖ := zero_lt_one.trans_le hc1_ge1
    rw [norm_div]
    calc ‖LFunctionTrivChar₁ N w‖ / ‖LFunctionTrivChar₁ N c‖
        ≤ (((97 / 32 : ℝ) * ‖c - 1‖) * (1 + (32 / 31) * N * (|s.im| + 65 / 32))) /
            ((3 / 5 : ℝ) * ‖c - 1‖) :=
          div_le_div₀ (by positivity) h_num (by positivity) h_den
      _ = (485 / 96 : ℝ) * (1 + (32 / 31) * N * (|s.im| + 65 / 32)) := by
          field_simp [hc1_pos.ne']; ring
      _ ≤ A ^ 2 := by
          dsimp only [A]
          nlinarith [sq_nonneg ((N : ℝ) - 1), hN_one, abs_nonneg s.im]
  · intro χ hχ
    refine h_bc_step (differentiable_LFunction hχ)
      (fun _ hw ↦ LFunction_ne_zero_of_re_gt χ (.inl hχ) hw)
      (fun hs2 ↦ (norm_logDeriv_LFunction_le_of_two_le_re χ hs2).trans (by norm_num)) fun w hw ↦ ?_
    obtain ⟨hw_pos, hw_re, hw_norm, _, _⟩ := hw_geom w hw
    have hhalf : min ((N.totient : ℝ) / 2)
        ((5 / 3 : ℝ) * √N * ((2 / Real.pi) * Real.log N + 1 / 8)) / w.re ≤ (16 / 31) * N := by
      rw [div_le_iff₀ hw_pos]
      have hmin : min ((N.totient : ℝ) / 2)
          ((5 / 3 : ℝ) * √N * ((2 / Real.pi) * Real.log N + 1 / 8)) ≤ (N.totient : ℝ) / 2 :=
        min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have h_num : ‖χ.LFunction w‖ ≤ (16 / 31) * N * (|s.im| + 97 / 32) :=
      (norm_LFunction_le_linear χ hχ hw_pos).trans
        (mul_le_mul hhalf hw_norm (norm_nonneg _) (by positivity))
    have h_den : (3 / 5 : ℝ) ≤ ‖χ.LFunction c‖ := h_six_pi2.trans (norm_LFunction_ge_half χ hc_re.ge)
    rw [norm_div]
    calc ‖χ.LFunction w‖ / ‖χ.LFunction c‖
        ≤ ((16 / 31) * N * (|s.im| + 97 / 32)) / (3 / 5 : ℝ) :=
          div_le_div₀ (by positivity) h_num (by norm_num) h_den
      _ ≤ A ^ 2 := by
          dsimp only [A]
          nlinarith [hN_one, abs_nonneg s.im]

end New

end
