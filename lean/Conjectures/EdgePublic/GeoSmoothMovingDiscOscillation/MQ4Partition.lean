import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP3Bound

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

private lemma dx_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ smTop (f i)) (w : ℂ) :
    dx (fun z => ∑ i ∈ s, f i z) w = ∑ i ∈ s, dx (f i) w := by
  have h := HasDerivAt.fun_sum (u := s) (A := fun i t => f i (w + (t : ℂ)))
    (A' := fun i => dx (f i) w) (x := (0 : ℝ)) fun i hi =>
    (hasDerivAt_x_comp ((hf i hi).differentiable smTop_ne_zero w)).congr_deriv
      (dx_eq_fderiv ((hf i hi).differentiable smTop_ne_zero w)).symm
  exact h.deriv

private lemma dy_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ smTop (f i)) (w : ℂ) :
    dy (fun z => ∑ i ∈ s, f i z) w = ∑ i ∈ s, dy (f i) w := by
  have h := HasDerivAt.fun_sum (u := s) (A := fun i t => f i (w + Complex.I * (t : ℂ)))
    (A' := fun i => dy (f i) w) (x := (0 : ℝ)) fun i hi =>
    (hasDerivAt_y_comp ((hf i hi).differentiable smTop_ne_zero w)).congr_deriv
      (dy_eq_fderiv ((hf i hi).differentiable smTop_ne_zero w)).symm
  exact h.deriv

private lemma dx_div_real {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    {w : ℂ} (hne : g w ≠ 0) :
    dx (fun z => f z / g z) w = (dx f w * g w - f w * dx g w) / g w ^ 2 := by
  have h1 := (hasDerivAt_x_comp (hf.differentiable smTop_ne_zero w)).congr_deriv
    (dx_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
  have h2 := (hasDerivAt_x_comp (hg.differentiable smTop_ne_zero w)).congr_deriv
    (dx_eq_fderiv (hg.differentiable smTop_ne_zero w)).symm
  exact (h1.div h2 (by simpa using hne)).deriv.trans (by simp)

private lemma dy_div_real {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    {w : ℂ} (hne : g w ≠ 0) :
    dy (fun z => f z / g z) w = (dy f w * g w - f w * dy g w) / g w ^ 2 := by
  have h1 := (hasDerivAt_y_comp (hf.differentiable smTop_ne_zero w)).congr_deriv
    (dy_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
  have h2 := (hasDerivAt_y_comp (hg.differentiable smTop_ne_zero w)).congr_deriv
    (dy_eq_fderiv (hg.differentiable smTop_ne_zero w)).symm
  exact (h1.div h2 (by simpa using hne)).deriv.trans (by simp)

private lemma deriv_scale_x {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g) (w : ℂ) (r : ℝ) :
    deriv (fun u : ℝ => g (w + ((r * u : ℝ) : ℂ))) 0 = r * dx g w ∧
    deriv (deriv (fun u : ℝ => g (w + ((r * u : ℝ) : ℂ)))) 0 = r ^ 2 * dx (dx g) w := by
  have h1 : ∀ s : ℝ, deriv (fun u : ℝ => g (w + ((r * u : ℝ) : ℂ))) s = r * dx g (w + ((r * s : ℝ) : ℂ)) := fun s => by
    have hl : HasDerivAt (fun u : ℝ => w + ((r * u : ℝ) : ℂ)) (r • (1 : ℂ)) s := by
      have h0 : HasDerivAt (fun u : ℝ => r * u) r s := by simpa using (hasDerivAt_id s).const_mul r
      have h0c : HasDerivAt (fun u : ℝ => ((r * u : ℝ) : ℂ)) (r : ℂ) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0).congr_deriv (by simp)
      exact (h0c.const_add w).congr_deriv (by simp [Complex.real_smul])
    have hfg := (hg.differentiable smTop_ne_zero (w + ((r * s : ℝ) : ℂ))).hasFDerivAt
    have hc := (hfg.comp_hasDerivAt s hl).deriv
    change deriv (fun u : ℝ => g (w + ((r * u : ℝ) : ℂ))) s = _ at hc
    rw [hc, map_smul, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero _), smul_eq_mul]
  refine ⟨by simpa only [mul_zero, Complex.ofReal_zero, add_zero] using h1 0, ?_⟩
  rw [show deriv (fun u : ℝ => g (w + ((r * u : ℝ) : ℂ))) = fun s => r * dx g (w + ((r * s : ℝ) : ℂ)) from funext h1]
  have hl : HasDerivAt (fun s : ℝ => w + ((r * s : ℝ) : ℂ)) (r • (1 : ℂ)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => r * s) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have h0c : HasDerivAt (fun s : ℝ => ((r * s : ℝ) : ℂ)) (r : ℂ) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0).congr_deriv (by simp)
    exact (h0c.const_add w).congr_deriv (by simp [Complex.real_smul])
  have hfg : HasFDerivAt (dx g) (fderiv ℝ (dx g) w) (w + ((r * (0 : ℝ) : ℝ) : ℂ)) := by
    simpa only [mul_zero, Complex.ofReal_zero, add_zero] using ((contDiff_dx hg).differentiable smTop_ne_zero w).hasFDerivAt
  have hc := ((hfg.comp_hasDerivAt (0 : ℝ) hl).const_mul r).deriv
  change deriv (fun s : ℝ => r * dx g (w + ((r * s : ℝ) : ℂ))) 0 = _ at hc
  rw [hc, map_smul, ← dx_eq_fderiv ((contDiff_dx hg).differentiable smTop_ne_zero w), smul_eq_mul]; ring

private lemma deriv_scale_y {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g) (w : ℂ) (r : ℝ) :
    deriv (fun u : ℝ => g (w + Complex.I * ((r * u : ℝ) : ℂ))) 0 = r * dy g w ∧
    deriv (deriv (fun u : ℝ => g (w + Complex.I * ((r * u : ℝ) : ℂ)))) 0 = r ^ 2 * dy (dy g) w := by
  have h1 : ∀ s : ℝ, deriv (fun u : ℝ => g (w + Complex.I * ((r * u : ℝ) : ℂ))) s = r * dy g (w + Complex.I * ((r * s : ℝ) : ℂ)) := fun s => by
    have hl : HasDerivAt (fun u : ℝ => w + Complex.I * ((r * u : ℝ) : ℂ)) (r • Complex.I) s := by
      have h0 : HasDerivAt (fun u : ℝ => r * u) r s := by simpa using (hasDerivAt_id s).const_mul r
      have h0c : HasDerivAt (fun u : ℝ => ((r * u : ℝ) : ℂ)) (r : ℂ) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0).congr_deriv (by simp)
      exact ((h0c.const_mul Complex.I).const_add w).congr_deriv (by simp [Complex.real_smul, mul_comm])
    have hfg := (hg.differentiable smTop_ne_zero (w + Complex.I * ((r * s : ℝ) : ℂ))).hasFDerivAt
    have hc := (hfg.comp_hasDerivAt s hl).deriv
    change deriv (fun u : ℝ => g (w + Complex.I * ((r * u : ℝ) : ℂ))) s = _ at hc
    rw [hc, map_smul, ← dy_eq_fderiv (hg.differentiable smTop_ne_zero _), smul_eq_mul]
  refine ⟨by simpa only [mul_zero, Complex.ofReal_zero, add_zero] using h1 0, ?_⟩
  rw [show deriv (fun u : ℝ => g (w + Complex.I * ((r * u : ℝ) : ℂ))) = fun s => r * dy g (w + Complex.I * ((r * s : ℝ) : ℂ)) from funext h1]
  have hl : HasDerivAt (fun s : ℝ => w + Complex.I * ((r * s : ℝ) : ℂ)) (r • Complex.I) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => r * s) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have h0c : HasDerivAt (fun s : ℝ => ((r * s : ℝ) : ℂ)) (r : ℂ) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0).congr_deriv (by simp)
    exact ((h0c.const_mul Complex.I).const_add w).congr_deriv (by simp [Complex.real_smul, mul_comm])
  have hfg : HasFDerivAt (dy g) (fderiv ℝ (dy g) w) (w + Complex.I * ((r * (0 : ℝ) : ℝ) : ℂ)) := by
    simpa only [mul_zero, Complex.ofReal_zero, add_zero] using ((contDiff_dy hg).differentiable smTop_ne_zero w).hasFDerivAt
  have hc := ((hfg.comp_hasDerivAt (0 : ℝ) hl).const_mul r).deriv
  change deriv (fun s : ℝ => r * dy g (w + Complex.I * ((r * s : ℝ) : ℂ))) 0 = _ at hc
  rw [hc, map_smul, ← dy_eq_fderiv ((contDiff_dy hg).differentiable smTop_ne_zero w), smul_eq_mul]; ring

/-- Clean 1D bound for `(f * θ / S)''` at `0` when `1 ≤ S 0`, `|f|, |f'|, |f''| ≤ M_f`,
    `|θ|, |θ'|, |θ''| ≤ M_θ`, `|S'| ≤ K₁`, `|S''| ≤ K₂`. -/
private lemma deriv2_mul_div_bound {f θ S : ℝ → ℝ} {M_f M_θ K₁ K₂ : ℝ}
    (hMf : 0 ≤ M_f) (hMθ : 0 ≤ M_θ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hf : ContDiff ℝ smTop f) (hθ : ContDiff ℝ smTop θ) (hS : ContDiff ℝ smTop S)
    (hS1 : 1 ≤ S 0)
    (hfb : |f 0| ≤ M_f ∧ |deriv f 0| ≤ M_f ∧ |deriv (deriv f) 0| ≤ M_f)
    (hθb : |θ 0| ≤ M_θ ∧ |deriv θ 0| ≤ M_θ ∧ |deriv (deriv θ) 0| ≤ M_θ)
    (hSb : |deriv S 0| ≤ K₁ ∧ |deriv (deriv S) 0| ≤ K₂) :
    |deriv (deriv (fun t => f t * θ t / S t)) 0| ≤
      M_f * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) := by
  have hS_ne : ∀ᶠ t in 𝓝 (0 : ℝ), S t ≠ 0 :=
    Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (0 : ℝ))) hS.continuous).mem_nhds (lt_of_lt_of_le zero_lt_one hS1))
      fun t ht => ht.ne'
  have h1_eq : deriv (fun t => f t * θ t / S t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((deriv f t * θ t + f t * deriv θ t) * S t - f t * θ t * deriv S t) / S t ^ 2 :=
    hS_ne.mono fun t ht => by
      have hdf := (hf.differentiable smTop_ne_zero t).hasDerivAt
      have hdθ := (hθ.differentiable smTop_ne_zero t).hasDerivAt
      have hdS := (hS.differentiable smTop_ne_zero t).hasDerivAt
      exact ((hdf.mul hdθ).div hdS ht).deriv
  rw [h1_eq.deriv_eq]
  have h2_le : (2 : WithTop ℕ∞) ≤ smTop := by
    change WithTop.some (2 : ℕ∞) ≤ WithTop.some (⊤ : ℕ∞); exact WithTop.coe_le_coe.mpr le_top
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (((hf.of_le h2_le).deriv' (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  have hdθ' : HasDerivAt (deriv θ) (deriv (deriv θ) 0) 0 :=
    (((hθ.of_le h2_le).deriv' (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  have hdS' : HasDerivAt (deriv S) (deriv (deriv S) 0) 0 :=
    (((hS.of_le h2_le).deriv' (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  have hdf := (hf.differentiable smTop_ne_zero 0).hasDerivAt
  have hdθ := (hθ.differentiable smTop_ne_zero 0).hasDerivAt
  have hdS := (hS.differentiable smTop_ne_zero 0).hasDerivAt
  let N : ℝ → ℝ := fun t => (deriv f t * θ t + f t * deriv θ t) * S t - f t * θ t * deriv S t
  have hNd : HasDerivAt N
      (((deriv (deriv f) 0 * θ 0 + deriv f 0 * deriv θ 0) + (deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0)) * S 0 +
       (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 -
       ((deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 + f 0 * θ 0 * deriv (deriv S) 0)) 0 := by
    have h1 := ((hdf'.mul hdθ).add (hdf.mul hdθ')).mul hdS
    have h2 := (hdf.mul hdθ).mul hdS'
    exact (h1.sub h2).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply])
  have hDd : HasDerivAt (fun t => S t ^ 2) (2 * S 0 * deriv S 0) 0 :=
    (hdS.pow 2).congr_deriv (by ring)
  have hQ : deriv (fun t => N t / S t ^ 2) 0 =
      ((((deriv (deriv f) 0 * θ 0 + deriv f 0 * deriv θ 0) + (deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0)) * S 0 +
       (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 -
       ((deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 + f 0 * θ 0 * deriv (deriv S) 0)) * S 0 ^ 2 -
       N 0 * (2 * S 0 * deriv S 0)) / (S 0 ^ 2) ^ 2 :=
    (hNd.div hDd (pow_ne_zero 2 (by linarith only [hS1]))).deriv
  change |deriv (fun t => N t / S t ^ 2) 0| ≤ _
  rw [hQ]
  have hSpos : 0 < S 0 := by linarith only [hS1]
  have hsimp : (((deriv (deriv f) 0 * θ 0 + deriv f 0 * deriv θ 0) + (deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0)) * S 0 +
       (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 -
       ((deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 + f 0 * θ 0 * deriv (deriv S) 0)) * S 0 ^ 2 -
       N 0 * (2 * S 0 * deriv S 0) =
      S 0 ^ 3 * (deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0) -
      S 0 ^ 2 * (f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0) +
      S 0 * (2 * f 0 * θ 0 * deriv S 0 ^ 2) := by dsimp [N]; ring
  have hdiv_eq :
      ((((deriv (deriv f) 0 * θ 0 + deriv f 0 * deriv θ 0) + (deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0)) * S 0 +
       (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 -
       ((deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0 + f 0 * θ 0 * deriv (deriv S) 0)) * S 0 ^ 2 -
       N 0 * (2 * S 0 * deriv S 0)) / (S 0 ^ 2) ^ 2 =
      (deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0) / S 0 -
      (f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0) / S 0 ^ 2 +
      2 * f 0 * θ 0 * deriv S 0 ^ 2 / S 0 ^ 3 := by
    rw [hsimp]; field_simp [hSpos.ne']
  rw [hdiv_eq]
  have hinv1 : |S 0|⁻¹ ≤ 1 := by rw [abs_of_pos hSpos]; exact inv_le_one_of_one_le₀ hS1
  have hinv2 : |S 0 ^ 2|⁻¹ ≤ 1 := by rw [abs_of_pos (pow_pos hSpos 2)]; exact inv_le_one_of_one_le₀ (by nlinarith only [hS1])
  have hinv3 : |S 0 ^ 3|⁻¹ ≤ 1 := by
    rw [abs_of_pos (pow_pos hSpos 3)]
    exact inv_le_one_of_one_le₀ (by nlinarith only [hS1, sq_nonneg (S 0)])
  have hb1 : |deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0| ≤ 4 * M_f * M_θ := by
    calc _ ≤ |deriv (deriv f) 0 * θ 0| + |2 * deriv f 0 * deriv θ 0| + |f 0 * deriv (deriv θ) 0| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (deriv f) 0| * |θ 0| + 2 * |deriv f 0| * |deriv θ 0| + |f 0| * |deriv (deriv θ) 0| := by
          simp [abs_mul]
      _ ≤ M_f * M_θ + 2 * M_f * M_θ + M_f * M_θ := by
          refine add_le_add (add_le_add (mul_le_mul hfb.2.2 hθb.1 (abs_nonneg _) hMf) ?_)
            (mul_le_mul hfb.1 hθb.2.2 (abs_nonneg _) hMf)
          nlinarith only [hfb.2.1, hθb.2.1, abs_nonneg (deriv f 0), abs_nonneg (deriv θ 0), hMf, hMθ]
      _ = 4 * M_f * M_θ := by ring
  have hb2 : |f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0| ≤
      M_f * M_θ * (K₂ + 4 * K₁) := by
    have hfg : |deriv f 0 * θ 0 + f 0 * deriv θ 0| ≤ 2 * M_f * M_θ := by
      calc _ ≤ |deriv f 0| * |θ 0| + |f 0| * |deriv θ 0| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ M_f * M_θ + M_f * M_θ := add_le_add (mul_le_mul hfb.2.1 hθb.1 (abs_nonneg _) hMf) (mul_le_mul hfb.1 hθb.2.1 (abs_nonneg _) hMf)
        _ = 2 * M_f * M_θ := by ring
    calc _ ≤ |f 0| * |θ 0| * |deriv (deriv S) 0| + 2 * |deriv f 0 * θ 0 + f 0 * deriv θ 0| * |deriv S 0| :=
          (abs_add_le _ _).trans_eq (by simp [abs_mul])
      _ ≤ M_f * M_θ * K₂ + 2 * (2 * M_f * M_θ) * K₁ := add_le_add (mul_le_mul (mul_le_mul hfb.1 hθb.1 (abs_nonneg _) hMf) hSb.2 (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hfg (by norm_num)) hSb.1 (abs_nonneg _) (by positivity))
      _ = M_f * M_θ * (K₂ + 4 * K₁) := by ring
  have hb3 : |2 * f 0 * θ 0 * deriv S 0 ^ 2| ≤ 2 * M_f * M_θ * K₁ ^ 2 := by
    calc |2 * f 0 * θ 0 * deriv S 0 ^ 2| = 2 * (|f 0| * |θ 0|) * |deriv S 0| ^ 2 := by
          simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * (M_f * M_θ) * K₁ ^ 2 := mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul hfb.1 hθb.1 (abs_nonneg _) hMf) (by norm_num))
          (pow_le_pow_left₀ (abs_nonneg _) hSb.1 2) (sq_nonneg _) (by positivity)
      _ = 2 * M_f * M_θ * K₁ ^ 2 := by ring
  have ht1 : |(deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0) / S 0| ≤ 4 * M_f * M_θ := by
    calc |(deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0) / S 0|
        = |deriv (deriv f) 0 * θ 0 + 2 * deriv f 0 * deriv θ 0 + f 0 * deriv (deriv θ) 0| * |S 0|⁻¹ := by rw [div_eq_mul_inv, abs_mul, abs_inv]
      _ ≤ (4 * M_f * M_θ) * 1 := mul_le_mul hb1 hinv1 (by positivity) (by positivity)
      _ = _ := mul_one _
  have ht2 : |(f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0) / S 0 ^ 2| ≤ M_f * M_θ * (K₂ + 4 * K₁) := by
    calc |(f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0) / S 0 ^ 2|
        = |f 0 * θ 0 * deriv (deriv S) 0 + 2 * (deriv f 0 * θ 0 + f 0 * deriv θ 0) * deriv S 0| * |S 0 ^ 2|⁻¹ := by rw [div_eq_mul_inv, abs_mul, abs_inv]
      _ ≤ (M_f * M_θ * (K₂ + 4 * K₁)) * 1 := mul_le_mul hb2 hinv2 (by positivity) (by positivity)
      _ = _ := mul_one _
  have ht3 : |2 * f 0 * θ 0 * deriv S 0 ^ 2 / S 0 ^ 3| ≤ 2 * M_f * M_θ * K₁ ^ 2 := by
    calc |2 * f 0 * θ 0 * deriv S 0 ^ 2 / S 0 ^ 3|
        = |2 * f 0 * θ 0 * deriv S 0 ^ 2| * |S 0 ^ 3|⁻¹ := by rw [div_eq_mul_inv, abs_mul, abs_inv]
      _ ≤ (2 * M_f * M_θ * K₁ ^ 2) * 1 := mul_le_mul hb3 hinv3 (by positivity) (by positivity)
      _ = _ := mul_one _
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 4 * M_f * M_θ + M_f * M_θ * (K₂ + 4 * K₁) + 2 * M_f * M_θ * K₁ ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
    _ = M_f * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) := by ring

/-- Smooth lattice partition of unity at scale `r/4` inside `ball z₀ (t/2)` (assuming `8 * r ≤ t`). -/
lemma exists_lattice_pou :
    ∃ C_pu C_cnt : ℝ, 0 < C_pu ∧ 0 < C_cnt ∧
      ∀ {z₀ : ℂ} {r t : ℝ}, 0 < r → 8 * r ≤ t →
        ∃ (pts : Finset (ℤ × ℤ)),
          (pts.card : ℝ) ≤ C_cnt * (t / r) ^ 2 ∧
          (∀ p ∈ pts, Metric.closedBall (z₀ + ((r / 8 * p.1 : ℝ) : ℂ) + ((r / 8 * p.2 : ℝ) : ℂ) * Complex.I) r ⊆
            Metric.closedBall z₀ t) ∧
          ∀ (ψ : ℂ → ℝ) (M_ψ : ℝ),
            ContDiff ℝ smTop ψ → tsupport ψ ⊆ Metric.closedBall z₀ (t / 2) → 0 ≤ M_ψ →
            (∀ w, |ψ w| ≤ M_ψ ∧ r * |dx ψ w| ≤ M_ψ ∧ r * |dy ψ w| ≤ M_ψ ∧ r ^ 2 * |dx (dx ψ) w| ≤ M_ψ ∧ r ^ 2 * |dy (dy ψ) w| ≤ M_ψ) →
            ∃ φ : (ℤ × ℤ) → ℂ → ℝ,
              (∀ p ∈ pts, ContDiff ℝ smTop (φ p) ∧
                tsupport (φ p) ⊆ Metric.closedBall (z₀ + ((r / 8 * p.1 : ℝ) : ℂ) + ((r / 8 * p.2 : ℝ) : ℂ) * Complex.I) (r / 4) ∧
                ∀ w, |dx (dx (φ p)) w + dy (dy (φ p)) w| ≤ C_pu * M_ψ / r ^ 2) ∧
              (∀ w, ∑ p ∈ pts, φ p w = ψ w) := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_radCut_bounds (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  let θ₀ : ℂ → ℝ := radCut (1 / 8) (1 / 4)
  have hθ₀_cd : ContDiff ℝ smTop θ₀ := contDiff_radCut (1 / 8) (1 / 4)
  let M_θ : ℝ := max 1 M₀
  have hMθ_pos : 0 < M_θ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K₁ : ℝ := 25 * M_θ
  let K₂ : ℝ := 25 * M_θ
  let C_pu : ℝ := 2 * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2)
  refine ⟨C_pu, 121, by positivity, by norm_num, ?_⟩
  intro z₀ r t hr hrt
  let s : ℝ := r / 8
  have hs_pos : 0 < s := by positivity
  let ctr : ℤ × ℤ → ℂ := fun p => z₀ + ((s * p.1 : ℝ) : ℂ) + ((s * p.2 : ℝ) : ℂ) * Complex.I
  let N : ℕ := Nat.ceil (t / (2 * s)) + 1
  let pts : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have hN_le : (N : ℝ) ≤ 4 * (t / r) + 2 := by
    have hc : (Nat.ceil (t / (2 * s)) : ℝ) < t / (2 * s) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith only [hrt, hr]) (by positivity))
    have hts : t / (2 * s) = 4 * (t / r) := by dsimp [s]; field_simp [hr.ne']; ring
    rw [show (N : ℝ) = (Nat.ceil (t / (2 * s)) : ℝ) + 1 by simp [N]]
    linarith only [hc, hts]
  have hcard : (pts.card : ℝ) ≤ 121 * (t / r) ^ 2 := by
    have h1 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by simp [Int.card_Icc]; omega
    have h2 : pts.card = (2 * N + 1) * (2 * N + 1) := by dsimp [pts]; rw [Finset.card_product, h1]
    have htr8 : 8 ≤ t / r := by rwa [le_div_iff₀ hr]
    have h3 : (2 * N + 1 : ℝ) ≤ 11 * (t / r) := by linarith only [hN_le, htr8]
    rw [h2]; push_cast
    nlinarith only [h3, htr8]
  have hsub_ball : ∀ p ∈ pts, Metric.closedBall (ctr p) r ⊆ Metric.closedBall z₀ t := fun p hp w hw => by
    simp only [pts, Finset.mem_product, Finset.mem_Icc] at hp
    have hp1 : |(p.1 : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hp.1.1, by exact_mod_cast hp.1.2⟩
    have hp2 : |(p.2 : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hp.2.1, by exact_mod_cast hp.2.2⟩
    have hdc : ‖ctr p - z₀‖ ≤ Real.sqrt 2 * (s * N) := by
      have hre : (ctr p - z₀).re = s * p.1 := by simp [ctr]
      have him : (ctr p - z₀).im = s * p.2 := by simp [ctr]
      have hns : ‖ctr p - z₀‖ ^ 2 = (s * p.1) ^ 2 + (s * p.2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
      have h1 : (s * p.1) ^ 2 ≤ (s * N) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp1 2) (sq_nonneg s)
      have h2 : (s * p.2) ^ 2 ≤ (s * N) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp2 2) (sq_nonneg s)
      have hsq : ‖ctr p - z₀‖ ^ 2 ≤ (Real.sqrt 2 * (s * N)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hns]; linarith only [h1, h2]
      nlinarith only [hsq, norm_nonneg (ctr p - z₀), show 0 ≤ Real.sqrt 2 * (s * N) by positivity]
    have hsn : Real.sqrt 2 * (s * N) ≤ 7 * t / 8 := by
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsn1 : s * N ≤ t / 2 + 2 * s := by
        calc s * N ≤ s * (4 * (t / r) + 2) := mul_le_mul_of_nonneg_left hN_le hs_pos.le
          _ = t / 2 + 2 * s := by dsimp [s]; field_simp [hr.ne']; ring
      have hs_t : 2 * s = r / 4 := by dsimp [s]; ring
      have htr : r ≤ t / 8 := by linarith only [hrt]
      nlinarith only [hsq2, hsn1, hs_t, htr, hr, show 0 ≤ s * N by positivity]
    have hwc : ‖w - ctr p‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    simp only [Metric.mem_closedBall, dist_eq_norm]
    calc ‖w - z₀‖ = ‖(w - ctr p) + (ctr p - z₀)‖ := by congr 1; ring
      _ ≤ ‖w - ctr p‖ + ‖ctr p - z₀‖ := norm_add_le _ _
      _ ≤ r + 7 * t / 8 := add_le_add hwc (hdc.trans hsn)
      _ ≤ t := by linarith only [hrt]
  refine ⟨pts, hcard, hsub_ball, ?_⟩
  let θ : ℤ × ℤ → ℂ → ℝ := fun p w => θ₀ ((w - ctr p) / (r : ℂ))
  have hθ_cd : ∀ p, ContDiff ℝ smTop (θ p) := fun p =>
    hθ₀_cd.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hθ_supp : ∀ p w, ‖w - ctr p‖ > r / 4 → θ p w = 0 := fun p w hgt => by
    dsimp [θ, θ₀]
    refine radCut_zero_of_ge (by norm_num) (by norm_num) ?_
    rw [norm_div, Complex.norm_of_nonneg hr.le, le_div_iff₀ hr]; linarith only [hgt]
  let S : ℂ → ℝ := fun w => ∑ p ∈ pts, θ p w
  have hS_cd : ContDiff ℝ smTop S := ContDiff.sum fun p _ => hθ_cd p
  have hS_nn : ∀ w, 0 ≤ S w := fun w => Finset.sum_nonneg fun p _ => (radCut_mem_Icc _ _ _).1
  have hS_ge1 : ∀ w ∈ Metric.closedBall z₀ (t / 2), 1 ≤ S w := fun w hw => by
    let j : ℤ := round ((w - z₀).re / s)
    let k : ℤ := round ((w - z₀).im / s)
    have hjm : |((w - z₀).re / s) - j| ≤ 1 / 2 := abs_sub_round _
    have hkm : |((w - z₀).im / s) - k| ≤ 1 / 2 := abs_sub_round _
    have hwn : ‖w - z₀‖ ≤ t / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hj_bd : |(j : ℝ)| ≤ (N : ℝ) := by
      have hre : |(w - z₀).re / s| ≤ t / (2 * s) := by
        rw [abs_div, abs_of_pos hs_pos]
        exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hwn) hs_pos.le).trans_eq (by ring)
      have h1 : |(j : ℝ)| ≤ |(w - z₀).re / s| + 1 / 2 := by
        calc |(j : ℝ)| = |((w - z₀).re / s) - (((w - z₀).re / s) - j)| := by congr 1; ring
          _ ≤ |(w - z₀).re / s| + |((w - z₀).re / s) - j| := abs_sub _ _
          _ ≤ _ := add_le_add le_rfl hjm
      have hceil : t / (2 * s) ≤ Nat.ceil (t / (2 * s)) := Nat.le_ceil _
      rw [show (N : ℝ) = (Nat.ceil (t / (2 * s)) : ℝ) + 1 by simp [N]]
      linarith only [hre, h1, hceil]
    have hk_bd : |(k : ℝ)| ≤ (N : ℝ) := by
      have him : |(w - z₀).im / s| ≤ t / (2 * s) := by
        rw [abs_div, abs_of_pos hs_pos]
        exact (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hwn) hs_pos.le).trans_eq (by ring)
      have h1 : |(k : ℝ)| ≤ |(w - z₀).im / s| + 1 / 2 := by
        calc |(k : ℝ)| = |((w - z₀).im / s) - (((w - z₀).im / s) - k)| := by congr 1; ring
          _ ≤ |(w - z₀).im / s| + |((w - z₀).im / s) - k| := abs_sub _ _
          _ ≤ _ := add_le_add le_rfl hkm
      have hceil : t / (2 * s) ≤ Nat.ceil (t / (2 * s)) := Nat.le_ceil _
      rw [show (N : ℝ) = (Nat.ceil (t / (2 * s)) : ℝ) + 1 by simp [N]]
      linarith only [him, h1, hceil]
    have hmem : (j, k) ∈ pts := by
      simp only [pts, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by exact_mod_cast (abs_le.mp hj_bd).1, by exact_mod_cast (abs_le.mp hj_bd).2⟩,
             ⟨by exact_mod_cast (abs_le.mp hk_bd).1, by exact_mod_cast (abs_le.mp hk_bd).2⟩⟩
    have hdist : ‖(w - ctr (j, k)) / (r : ℂ)‖ ≤ 1 / 8 := by
      have hre : (w - ctr (j, k)).re = s * ((w - z₀).re / s - j) := by
        simp [ctr]; field_simp [hs_pos.ne']; ring
      have him : (w - ctr (j, k)).im = s * ((w - z₀).im / s - k) := by
        simp [ctr]; field_simp [hs_pos.ne']; ring
      have hns : ‖w - ctr (j, k)‖ ^ 2 ≤ s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have h1 : ((w - z₀).re / s - j) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith only [hjm, abs_nonneg ((w - z₀).re / s - j)]
        have h2 : ((w - z₀).im / s - k) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith only [hkm, abs_nonneg ((w - z₀).im / s - k)]
        nlinarith only [h1, h2, sq_nonneg s]
      rw [norm_div, Complex.norm_of_nonneg hr.le, div_le_iff₀ hr]
      have : ‖w - ctr (j, k)‖ ≤ s := by nlinarith only [hns, hs_pos, norm_nonneg (w - ctr (j, k))]
      dsimp [s] at this; linarith only [this]
    have h1 : θ (j, k) w = 1 := radCut_one_of_le (by norm_num) (by norm_num) hdist
    calc (1 : ℝ) = θ (j, k) w := h1.symm
      _ ≤ ∑ p ∈ pts, θ p w := Finset.single_le_sum (fun p _ => (radCut_mem_Icc _ _ _).1) hmem
  -- At every `w`, at most 25 lattice points `p` have `θ p` nonzero in a neighborhood of `w`.
  have hS_deriv_bd : ∀ w, (∀ p ∈ pts,
      |θ p w| ≤ M_θ ∧
      r * |dx (θ p) w| ≤ M_θ ∧ r * |dy (θ p) w| ≤ M_θ ∧
      r ^ 2 * |dx (dx (θ p)) w| ≤ M_θ ∧ r ^ 2 * |dy (dy (θ p)) w| ≤ M_θ) ∧
      (r * |dx S w| ≤ K₁ ∧ r * |dy S w| ≤ K₁ ∧ r ^ 2 * |dx (dx S) w| ≤ K₂ ∧ r ^ 2 * |dy (dy S) w| ≤ K₂) := by
    intro w
    have hθ_sc : ∀ p q,
        dx (θ p) q = dx θ₀ ((q - ctr p) / (r : ℂ)) / r ∧
        dy (θ p) q = dy θ₀ ((q - ctr p) / (r : ℂ)) / r ∧
        dx (dx (θ p)) q = dx (dx θ₀) ((q - ctr p) / (r : ℂ)) / r ^ 2 ∧
        dy (dy (θ p)) q = dy (dy θ₀) ((q - ctr p) / (r : ℂ)) / r ^ 2 := fun p q => by
      have hd1 : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g → ∀ z,
          dx (fun y => g ((y - ctr p) / (r : ℂ))) z = dx g ((z - ctr p) / (r : ℂ)) / r := fun g hg z => by
        have hl : HasDerivAt (fun u : ℝ => (z + (u : ℂ) - ctr p) / (r : ℂ)) ((r⁻¹ : ℝ) • (1 : ℂ)) 0 :=
          (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z).sub_const (ctr p)).div_const (r : ℂ)
            |>.congr_deriv (by simp [Complex.real_smul, Complex.ofReal_inv, one_div, Complex.ofRealCLM_apply])
        have hf : HasFDerivAt g (fderiv ℝ g ((z - ctr p) / (r : ℂ))) ((z + ((0 : ℝ) : ℂ) - ctr p) / (r : ℂ)) := by
          simpa only [Complex.ofReal_zero, add_zero] using (hg.differentiable smTop_ne_zero _).hasFDerivAt
        have hc := (hf.comp_hasDerivAt (0 : ℝ) hl).deriv
        change deriv (fun u : ℝ => g ((z + (u : ℂ) - ctr p) / (r : ℂ))) 0 = _ at hc
        change deriv (fun u : ℝ => g ((z + (u : ℂ) - ctr p) / (r : ℂ))) 0 = _
        rw [hc, map_smul, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero _), smul_eq_mul, inv_mul_eq_div]
      have hd2 : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g → ∀ z,
          dy (fun y => g ((y - ctr p) / (r : ℂ))) z = dy g ((z - ctr p) / (r : ℂ)) / r := fun g hg z => by
        have hl : HasDerivAt (fun u : ℝ => (z + Complex.I * (u : ℂ) - ctr p) / (r : ℂ)) ((r⁻¹ : ℝ) • Complex.I) 0 :=
          ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z).sub_const (ctr p)).div_const (r : ℂ)
            |>.congr_deriv (by simp [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul, Complex.ofRealCLM_apply, mul_comm])
        have hf : HasFDerivAt g (fderiv ℝ g ((z - ctr p) / (r : ℂ))) ((z + Complex.I * ((0 : ℝ) : ℂ) - ctr p) / (r : ℂ)) := by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hg.differentiable smTop_ne_zero _).hasFDerivAt
        have hc := (hf.comp_hasDerivAt (0 : ℝ) hl).deriv
        change deriv (fun u : ℝ => g ((z + Complex.I * (u : ℂ) - ctr p) / (r : ℂ))) 0 = _ at hc
        change deriv (fun u : ℝ => g ((z + Complex.I * (u : ℂ) - ctr p) / (r : ℂ))) 0 = _
        rw [hc, map_smul, ← dy_eq_fderiv (hg.differentiable smTop_ne_zero _), smul_eq_mul, inv_mul_eq_div]
      have hx1 : dx (θ p) = fun y => dx θ₀ ((y - ctr p) / (r : ℂ)) / r := funext fun y => hd1 θ₀ hθ₀_cd y
      have hy1 : dy (θ p) = fun y => dy θ₀ ((y - ctr p) / (r : ℂ)) / r := funext fun y => hd2 θ₀ hθ₀_cd y
      refine ⟨hd1 θ₀ hθ₀_cd q, hd2 θ₀ hθ₀_cd q, ?_, ?_⟩
      · rw [hx1]
        have hd_c : DifferentiableAt ℝ (fun y => dx θ₀ ((y - ctr p) / (r : ℂ))) q :=
          ((contDiff_dx hθ₀_cd).comp ((contDiff_id.sub contDiff_const).div_const _)).differentiable smTop_ne_zero q
        have hdc : dx (fun y => dx θ₀ ((y - ctr p) / (r : ℂ)) / r) q = dx (fun y => dx θ₀ ((y - ctr p) / (r : ℂ))) q / r := by
          dsimp [dx]
          exact (((hasDerivAt_x_comp hd_c).congr_deriv (dx_eq_fderiv hd_c).symm).div_const r).deriv
        rw [hdc, hd1 (dx θ₀) (contDiff_dx hθ₀_cd) q]; ring
      · rw [hy1]
        have hd_c : DifferentiableAt ℝ (fun y => dy θ₀ ((y - ctr p) / (r : ℂ))) q :=
          ((contDiff_dy hθ₀_cd).comp ((contDiff_id.sub contDiff_const).div_const _)).differentiable smTop_ne_zero q
        have hdc : dy (fun y => dy θ₀ ((y - ctr p) / (r : ℂ)) / r) q = dy (fun y => dy θ₀ ((y - ctr p) / (r : ℂ))) q / r := by
          dsimp [dy]
          exact (((hasDerivAt_y_comp hd_c).congr_deriv (dy_eq_fderiv hd_c).symm).div_const r).deriv
        rw [hdc, hd2 (dy θ₀) (contDiff_dy hθ₀_cd) q]; ring
    have hθ_bd : ∀ p ∈ pts, |θ p w| ≤ M_θ ∧ r * |dx (θ p) w| ≤ M_θ ∧ r * |dy (θ p) w| ≤ M_θ ∧
        r ^ 2 * |dx (dx (θ p)) w| ≤ M_θ ∧ r ^ 2 * |dy (dy (θ p)) w| ≤ M_θ := fun p _ => by
      obtain ⟨h1, h2, h3, h4⟩ := hθ_sc p w
      obtain ⟨b1, b2, b3, _, b5⟩ := hM₀ ((w - ctr p) / (r : ℂ))
      have h0 := radCut_mem_Icc (1 / 8) (1 / 4) ((w - ctr p) / (r : ℂ))
      refine ⟨by dsimp [θ, θ₀]; rw [abs_of_nonneg h0.1]; exact h0.2.trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩
      · rw [h1, abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']; exact b1.trans (le_max_right _ _)
      · rw [h2, abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']; exact b2.trans (le_max_right _ _)
      · rw [h3, abs_div, abs_of_pos (pow_pos hr 2), mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]; exact b3.trans (le_max_right _ _)
      · rw [h4, abs_div, abs_of_pos (pow_pos hr 2), mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]; exact b5.trans (le_max_right _ _)
    let j₀ : ℤ := ⌊(w - z₀).re / s⌋
    let k₀ : ℤ := ⌊(w - z₀).im / s⌋
    let near : Finset (ℤ × ℤ) := Finset.Icc (j₀ - 2) (j₀ + 2) ×ˢ Finset.Icc (k₀ - 2) (k₀ + 2)
    have hnear_card : near.card = 25 := by
      have hc : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a => by
        rw [Int.card_Icc]; omega
      dsimp only [near]; rw [Finset.card_product, hc j₀, hc k₀]
    have hvan : ∀ p ∈ pts, p ∉ near →
        dx (θ p) w = 0 ∧ dy (θ p) w = 0 ∧ dx (dx (θ p)) w = 0 ∧ dy (dy (θ p)) w = 0 := fun p _ hpn => by
      have hgt : r / 4 < ‖w - ctr p‖ := by
        by_contra hle; push Not at hle
        have hre_le : |(w - ctr p).re| ≤ 2 * s := (Complex.abs_re_le_norm _).trans (by dsimp [s]; linarith only [hle])
        have him_le : |(w - ctr p).im| ≤ 2 * s := (Complex.abs_im_le_norm _).trans (by dsimp [s]; linarith only [hle])
        have hr1 : |(w - z₀).re / s - p.1| ≤ 2 := by
          have hreq : (w - ctr p).re = s * ((w - z₀).re / s - p.1) := by simp [ctr]; field_simp [hs_pos.ne']; ring
          rw [hreq, abs_mul, abs_of_pos hs_pos] at hre_le; nlinarith only [hre_le, hs_pos]
        have hi1 : |(w - z₀).im / s - p.2| ≤ 2 := by
          have hieq : (w - ctr p).im = s * ((w - z₀).im / s - p.2) := by simp [ctr]; field_simp [hs_pos.ne']; ring
          rw [hieq, abs_mul, abs_of_pos hs_pos] at him_le; nlinarith only [him_le, hs_pos]
        have hf1 := Int.floor_le ((w - z₀).re / s); have hf2 := Int.lt_floor_add_one ((w - z₀).re / s)
        have hg1 := Int.floor_le ((w - z₀).im / s); have hg2 := Int.lt_floor_add_one ((w - z₀).im / s)
        apply hpn; simp only [near, Finset.mem_product, Finset.mem_Icc]
        have h1 : (j₀ - 2 : ℝ) ≤ (p.1 : ℝ) := by linarith only [(abs_le.mp hr1).2, hf1]
        have h2 : (p.1 : ℝ) < (j₀ + 3 : ℝ) := by linarith only [(abs_le.mp hr1).1, hf2]
        have h3 : (k₀ - 2 : ℝ) ≤ (p.2 : ℝ) := by linarith only [(abs_le.mp hi1).2, hg1]
        have h4 : (p.2 : ℝ) < (k₀ + 3 : ℝ) := by linarith only [(abs_le.mp hi1).1, hg2]
        have h1' : j₀ - 2 ≤ p.1 := by exact_mod_cast h1
        have h2' : p.1 < j₀ + 3 := by exact_mod_cast h2
        have h3' : k₀ - 2 ≤ p.2 := by exact_mod_cast h3
        have h4' : p.2 < k₀ + 3 := by exact_mod_cast h4
        exact ⟨⟨h1', by omega⟩, ⟨h3', by omega⟩⟩
      have hev : θ p =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr hgt)) fun q hq => by
          apply hθ_supp p q
          have hd : ‖q - w‖ < ‖w - ctr p‖ - r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
          have ht : ‖w - ctr p‖ ≤ ‖q - ctr p‖ + ‖q - w‖ := by
            calc ‖w - ctr p‖ = ‖(q - ctr p) - (q - w)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          linarith only [hd, ht]
      have hdx0 : dx (θ p) =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (sub_pos.mpr hgt))) fun q hq =>
          dx_zero_of_ev_zero (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun y hy => by
            apply hθ_supp p y
            have hd : ‖y - w‖ < ‖w - ctr p‖ - r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have ht : ‖w - ctr p‖ ≤ ‖y - ctr p‖ + ‖y - w‖ := by
              calc ‖w - ctr p‖ = ‖(y - ctr p) - (y - w)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            linarith only [hd, ht])
      have hdy0 : dy (θ p) =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (sub_pos.mpr hgt))) fun q hq =>
          dy_zero_of_ev_zero (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun y hy => by
            apply hθ_supp p y
            have hd : ‖y - w‖ < ‖w - ctr p‖ - r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have ht : ‖w - ctr p‖ ≤ ‖y - ctr p‖ + ‖y - w‖ := by
              calc ‖w - ctr p‖ = ‖(y - ctr p) - (y - w)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            linarith only [hd, ht])
      exact ⟨dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev, dx_zero_of_ev_zero hdx0, dy_zero_of_ev_zero hdy0⟩
    have hsum_bd : ∀ (F : ℤ × ℤ → ℝ) (B : ℝ), 0 ≤ B → (∀ p ∈ pts, |F p| ≤ B) →
        (∀ p ∈ pts, p ∉ near → F p = 0) → |∑ p ∈ pts, F p| ≤ 25 * B := fun F B hB hbd hzv => by
      have heq : ∑ p ∈ pts, F p = ∑ p ∈ pts ∩ near, F p :=
        (Finset.sum_subset Finset.inter_subset_left fun p hp hpn =>
          hzv p hp fun h => hpn (Finset.mem_inter.mpr ⟨hp, h⟩)).symm
      rw [heq]
      calc |∑ p ∈ pts ∩ near, F p| ≤ ∑ p ∈ pts ∩ near, |F p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ pts ∩ near, B := Finset.sum_le_sum fun p hp => hbd p (Finset.mem_inter.mp hp).1
        _ = ((pts ∩ near).card : ℝ) * B := by simp
        _ ≤ (near.card : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hB
        _ = 25 * B := by rw [hnear_card]; norm_num
    refine ⟨hθ_bd, ?_, ?_, ?_, ?_⟩
    · dsimp only [S]; rw [dx_sum_finset pts (fun p _ => hθ_cd p) w]
      have hmul : r * |∑ p ∈ pts, dx (θ p) w| = |∑ p ∈ pts, r * dx (θ p) w| := by
        rw [← Finset.mul_sum, abs_mul, abs_of_pos hr]
      rw [hmul]
      exact hsum_bd _ M_θ hMθ_pos.le (fun p hp => by rw [abs_mul, abs_of_pos hr]; exact (hθ_bd p hp).2.1)
        (fun p hp hn => by simp [(hvan p hp hn).1])
    · dsimp only [S]; rw [dy_sum_finset pts (fun p _ => hθ_cd p) w]
      have hmul : r * |∑ p ∈ pts, dy (θ p) w| = |∑ p ∈ pts, r * dy (θ p) w| := by
        rw [← Finset.mul_sum, abs_mul, abs_of_pos hr]
      rw [hmul]
      exact hsum_bd _ M_θ hMθ_pos.le (fun p hp => by rw [abs_mul, abs_of_pos hr]; exact (hθ_bd p hp).2.2.1)
        (fun p hp hn => by simp [(hvan p hp hn).2.1])
    · have hxx : dx (dx S) w = ∑ p ∈ pts, dx (dx (θ p)) w := by
        rw [show dx S = fun q => ∑ p ∈ pts, dx (θ p) q from funext fun q => dx_sum_finset pts (fun p _ => hθ_cd p) q]
        exact dx_sum_finset pts (fun p _ => contDiff_dx (hθ_cd p)) w
      rw [hxx]
      have hmul : r ^ 2 * |∑ p ∈ pts, dx (dx (θ p)) w| = |∑ p ∈ pts, r ^ 2 * dx (dx (θ p)) w| := by
        rw [← Finset.mul_sum, abs_mul, abs_of_pos (pow_pos hr 2)]
      rw [hmul]
      exact hsum_bd _ M_θ hMθ_pos.le (fun p hp => by rw [abs_mul, abs_of_pos (pow_pos hr 2)]; exact (hθ_bd p hp).2.2.2.1)
        (fun p hp hn => by simp [(hvan p hp hn).2.2.1])
    · have hyy : dy (dy S) w = ∑ p ∈ pts, dy (dy (θ p)) w := by
        rw [show dy S = fun q => ∑ p ∈ pts, dy (θ p) q from funext fun q => dy_sum_finset pts (fun p _ => hθ_cd p) q]
        exact dy_sum_finset pts (fun p _ => contDiff_dy (hθ_cd p)) w
      rw [hyy]
      have hmul : r ^ 2 * |∑ p ∈ pts, dy (dy (θ p)) w| = |∑ p ∈ pts, r ^ 2 * dy (dy (θ p)) w| := by
        rw [← Finset.mul_sum, abs_mul, abs_of_pos (pow_pos hr 2)]
      rw [hmul]
      exact hsum_bd _ M_θ hMθ_pos.le (fun p hp => by rw [abs_mul, abs_of_pos (pow_pos hr 2)]; exact (hθ_bd p hp).2.2.2.2)
        (fun p hp hn => by simp [(hvan p hp hn).2.2.2])
  -- Now construct `φ p w := if 1/2 ≤ S w then ψ w * θ p w / S w else 0` (smooth everywhere since `tsupport ψ ⊆ {S ≥ 1}`!).
  intro ψ M_ψ hψ_cd hψ_supp hMψ hψ_bd
  let φ : ℤ × ℤ → ℂ → ℝ := fun p w => if 1 / 2 < S w then ψ w * θ p w / S w else 0
  refine ⟨φ, fun p hp => ?_, fun w => ?_⟩
  · have hφ_cd : ContDiff ℝ smTop (φ p) := contDiff_iff_contDiffAt.mpr fun w => by
      by_cases hgt : 1 / 2 < S w
      · have hev : φ p =ᶠ[𝓝 w] fun q => ψ q * θ p q / S q :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hS_cd.continuous).mem_nhds hgt)
            fun q hq => by dsimp [φ]; exact ite_eq_left hq
        exact ((hψ_cd.mul (hθ_cd p)).contDiffAt.div hS_cd.contDiffAt (by linarith only [hgt])).congr_of_eventuallyEq hev
      · have hnot : w ∉ tsupport ψ := fun h => by have := hS_ge1 w (hψ_supp h); linarith only [this, not_lt.mp hgt]
        have hev : φ p =ᶠ[𝓝 w] fun _ => 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun q hq => by dsimp [φ]; split_ifs <;> simp [hq]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hφ_ts : tsupport (φ p) ⊆ Metric.closedBall (ctr p) (r / 4) :=
      closure_minimal (fun w hw => by
        by_contra hb
        have hgt : r / 4 < ‖w - ctr p‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
        exact hw (by dsimp [φ]; split_ifs <;> simp [hθ_supp p w hgt])) Metric.isClosed_closedBall
    refine ⟨hφ_cd, hφ_ts, fun w => ?_⟩
    by_cases hmem : w ∈ tsupport ψ
    · have hS1 : 1 ≤ S w := hS_ge1 w (hψ_supp hmem)
      have hgt : 1 / 2 < S w := by linarith only [hS1]
      have hnb : φ p =ᶠ[𝓝 w] fun q => ψ q * θ p q / S q :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hS_cd.continuous).mem_nhds hgt)
          fun q hq => by dsimp [φ]; exact ite_eq_left hq
      obtain ⟨hψ1, hψ2, hψ3, hψ4, hψ5⟩ := hψ_bd w
      obtain ⟨hθ_all, hS1x, hS1y, hS2x, hS2y⟩ := hS_deriv_bd w
      obtain ⟨hθ1, hθ2, hθ3, hθ4, hθ5⟩ := hθ_all p hp
      have hrx_bd : |dx (dx (φ p)) w| ≤ M_ψ * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) / r ^ 2 := by
        have hline_x : ContDiff ℝ smTop (fun u : ℝ => w + ((r * u : ℝ) : ℂ)) :=
          contDiff_const.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
        let fx : ℝ → ℝ := fun u => ψ (w + ((r * u : ℝ) : ℂ))
        let θx : ℝ → ℝ := fun u => θ p (w + ((r * u : ℝ) : ℂ))
        let Sx : ℝ → ℝ := fun u => S (w + ((r * u : ℝ) : ℂ))
        have hφ_x : (fun s : ℝ => φ p (w + ((r * s : ℝ) : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => fx s * θx s / Sx s :=
          Filter.eventually_of_mem (hline_x.continuous.continuousAt.tendsto.eventually
            ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hS_cd.continuous).mem_nhds (by simpa using hgt))) fun s hs => by
              dsimp only [φ, fx, θx, Sx]; exact ite_eq_left hs
        have h2eq : r ^ 2 * dx (dx (φ p)) w = deriv (deriv (fun s : ℝ => fx s * θx s / Sx s)) 0 := by
          rw [← (deriv_scale_x hφ_cd w r).2]
          exact hφ_x.deriv.deriv_eq
        have hbd := deriv2_mul_div_bound (f := fx) (θ := θx) (S := Sx) (M_f := M_ψ) (M_θ := M_θ) (K₁ := K₁) (K₂ := K₂)
          hMψ hMθ_pos.le (by positivity) (by positivity)
          (hψ_cd.comp hline_x) ((hθ_cd p).comp hline_x) (hS_cd.comp hline_x)
          (by simpa [Sx] using hS1)
          ⟨by simpa [fx] using hψ1,
           by rw [(deriv_scale_x hψ_cd w r).1, abs_mul, abs_of_pos hr]; exact hψ2,
           by rw [(deriv_scale_x hψ_cd w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hψ4⟩
          ⟨by simpa [θx] using hθ1,
           by rw [(deriv_scale_x (hθ_cd p) w r).1, abs_mul, abs_of_pos hr]; exact hθ2,
           by rw [(deriv_scale_x (hθ_cd p) w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hθ4⟩
          ⟨by rw [(deriv_scale_x hS_cd w r).1, abs_mul, abs_of_pos hr]; exact hS1x,
           by rw [(deriv_scale_x hS_cd w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hS2x⟩
        rw [← h2eq, abs_mul, abs_of_pos (pow_pos hr 2)] at hbd
        exact (le_div_iff₀ (pow_pos hr 2)).mpr (by linarith only [hbd])
      have hry_bd : |dy (dy (φ p)) w| ≤ M_ψ * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) / r ^ 2 := by
        have hline_y : ContDiff ℝ smTop (fun u : ℝ => w + Complex.I * ((r * u : ℝ) : ℂ)) :=
          contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
        let fy : ℝ → ℝ := fun u => ψ (w + Complex.I * ((r * u : ℝ) : ℂ))
        let θy : ℝ → ℝ := fun u => θ p (w + Complex.I * ((r * u : ℝ) : ℂ))
        let Sy : ℝ → ℝ := fun u => S (w + Complex.I * ((r * u : ℝ) : ℂ))
        have hφ_y : (fun s : ℝ => φ p (w + Complex.I * ((r * s : ℝ) : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => fy s * θy s / Sy s :=
          Filter.eventually_of_mem (hline_y.continuous.continuousAt.tendsto.eventually
            ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hS_cd.continuous).mem_nhds (by simpa using hgt))) fun s hs => by
              dsimp only [φ, fy, θy, Sy]; exact ite_eq_left hs
        have h2eq : r ^ 2 * dy (dy (φ p)) w = deriv (deriv (fun s : ℝ => fy s * θy s / Sy s)) 0 := by
          rw [← (deriv_scale_y hφ_cd w r).2]
          exact hφ_y.deriv.deriv_eq
        have hbd := deriv2_mul_div_bound (f := fy) (θ := θy) (S := Sy) (M_f := M_ψ) (M_θ := M_θ) (K₁ := K₁) (K₂ := K₂)
          hMψ hMθ_pos.le (by positivity) (by positivity)
          (hψ_cd.comp hline_y) ((hθ_cd p).comp hline_y) (hS_cd.comp hline_y)
          (by simpa [Sy] using hS1)
          ⟨by simpa [fy] using hψ1,
           by rw [(deriv_scale_y hψ_cd w r).1, abs_mul, abs_of_pos hr]; exact hψ3,
           by rw [(deriv_scale_y hψ_cd w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hψ5⟩
          ⟨by simpa [θy] using hθ1,
           by rw [(deriv_scale_y (hθ_cd p) w r).1, abs_mul, abs_of_pos hr]; exact hθ3,
           by rw [(deriv_scale_y (hθ_cd p) w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hθ5⟩
          ⟨by rw [(deriv_scale_y hS_cd w r).1, abs_mul, abs_of_pos hr]; exact hS1y,
           by rw [(deriv_scale_y hS_cd w r).2, abs_mul, abs_of_pos (pow_pos hr 2)]; exact hS2y⟩
        rw [← h2eq, abs_mul, abs_of_pos (pow_pos hr 2)] at hbd
        exact (le_div_iff₀ (pow_pos hr 2)).mpr (by linarith only [hbd])
      calc |dx (dx (φ p)) w + dy (dy (φ p)) w|
          ≤ |dx (dx (φ p)) w| + |dy (dy (φ p)) w| := abs_add_le _ _
        _ ≤ M_ψ * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) / r ^ 2 +
            M_ψ * M_θ * (4 + 4 * K₁ + K₂ + 2 * K₁ ^ 2) / r ^ 2 := add_le_add hrx_bd hry_bd
        _ = C_pu * M_ψ / r ^ 2 := by dsimp [C_pu]; ring
    · have hnot : φ p =ᶠ[𝓝 w] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hmem).mono fun q hq => by dsimp [φ]; split_ifs <;> simp [hq]
      have hdx0 : dx (φ p) =ᶠ[𝓝 w] fun _ => 0 :=
        (Filter.eventually_of_mem (isOpen_compl_iff.mpr (isClosed_tsupport ψ) |>.mem_nhds hmem) fun q hq =>
          dx_zero_of_ev_zero ((notMem_tsupport_iff_eventuallyEq.mp hq).mono fun y hy => by dsimp [φ]; split_ifs <;> simp [hy]))
      have hdy0 : dy (φ p) =ᶠ[𝓝 w] fun _ => 0 :=
        (Filter.eventually_of_mem (isOpen_compl_iff.mpr (isClosed_tsupport ψ) |>.mem_nhds hmem) fun q hq =>
          dy_zero_of_ev_zero ((notMem_tsupport_iff_eventuallyEq.mp hq).mono fun y hy => by dsimp [φ]; split_ifs <;> simp [hy]))
      rw [dx_zero_of_ev_zero hdx0, dy_zero_of_ev_zero hdy0]; simp; positivity
  · by_cases hgt : 1 / 2 < S w
    · have hne : S w ≠ 0 := by linarith only [hgt]
      simp_rw [show ∀ p, φ p w = ψ w * θ p w / S w from fun p => by dsimp [φ]; exact ite_eq_left hgt]
      rw [← Finset.sum_div, ← Finset.mul_sum, show ∑ p ∈ pts, θ p w = S w from rfl, mul_div_cancel_right₀ _ hne]
    · have hψ0 : ψ w = 0 := by
        by_contra hn; have := hS_ge1 w (hψ_supp (subset_tsupport ψ hn)); linarith only [this, not_lt.mp hgt]
      simp [φ, hψ0]

end GeoMovingDisc
