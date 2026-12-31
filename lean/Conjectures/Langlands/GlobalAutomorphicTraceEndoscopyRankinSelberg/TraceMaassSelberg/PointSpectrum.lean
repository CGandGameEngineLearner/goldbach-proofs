
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Poles


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open Filter Topology
open scoped ComplexConjugate

variable {C : Type} {φ : Wave C}

/-- The tail of an ℓ²-vector tends to zero, also with the modified base mass. -/
theorem ray_decay {w : ℝ} (h : Memℓp (fun x => density w x * φ x) 2) :
    Tendsto (ray φ) atTop (𝓝 0) := by
  have hi : Function.Injective (fun n : ℕ => Sum.inr ((),n) : ℕ → Domain C Unit) :=
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2
  have hs := ((h.summable (by norm_num)).comp_injective hi).tendsto_atTop_zero
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n =>
    simp [Function.comp_apply, density, ray, Real.sqrt_sq (norm_nonneg _)]

variable [Fintype C] {J : Jacobi C} {u m : ℂ}

theorem Eisenstein.not_l2 (h : Eisenstein J u m φ) (hu : ‖u‖ = 1)
    (hne : u ≠ conj u) : ¬ Memℓp (fun x => density J.w x * φ x) 2 := by
  intro hl
  have ht := ray_decay hl
  have hlim := ((ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_mul u⁻¹)).norm
  simp only [mul_zero, sub_zero, norm_zero] at hlim
  have hk : (0 : ℝ) = ‖u - u⁻¹‖ := by
    apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    filter_upwards with n
    change ‖ray φ (n+1) - u⁻¹ * ray φ n‖ = _
    rw [h.constant, h.constant, show plane u m (n+1) - u⁻¹ * plane u m n =
      u^n * (u - u⁻¹) by simp only [plane, pow_succ]; ring, norm_mul, norm_pow, hu,
      one_pow, one_mul]
  exact hne ((sub_eq_zero.mp (norm_eq_zero.mp hk.symm)).trans (Complex.inv_eq_conj hu))

theorem flux_decay (hl : Memℓp (fun x => density J.w x * φ x) 2) :
    Tendsto (fun T => flux T φ φ) atTop (𝓝 0) := by
  have h := ray_decay hl
  have hc : Tendsto (fun n => conj (ray φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp h
  have e := tendsto_add_atTop_nat 1
  simpa only [flux, Function.comp_apply, mul_zero, sub_zero] using ((h.comp e).mul hc).sub (h.mul (hc.comp e))

omit [Fintype C] in
theorem density_ne {w : ℝ} (hw : 0 < w) (x : Domain C Unit) :
    density w x ≠ 0 := by
  rcases x with (_ | ⟨⟨⟩, _ | _⟩) <;> simp [density, (Real.sqrt_pos.2 hw).ne']

theorem mass_lower_bound (J : Jacobi C) (φ : Wave C) (x : Domain C Unit)
    {T : ℕ} (h : height x ≤ T) :
    ‖density J.w x * φ x‖^2 ≤ (pairing J.w T φ φ).re := by
  rw [pairing_norm J.pos, Complex.ofReal_re]
  have he : packet J.w T φ x = density J.w x * φ x := by
    simp [packet, truncated, cut, h]
  rw [← he]
  exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) _ _) _

/-- Nonzero square-summable eigenfunctions have real eigenvalue.
The proof takes the Green boundary to infinity. -/
theorem eigenvalue_real (he : J.Eigen u φ) (hn : φ ≠ 0)
    (hl : Memℓp (fun x => density J.w x * φ x) 2) : (eigenvalue u).im = 0 := by
  by_contra hi
  have hd : eigenvalue u - conj (eigenvalue u) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt Complex.conj_eq_iff_im.mp hi))
  have ht : Tendsto (fun T => pairing J.w T φ φ) atTop (𝓝 0) := by
    have hlim := (flux_decay (J := J) hl).div_const (eigenvalue u - conj (eigenvalue u))
    rw [zero_div] at hlim
    exact hlim.congr' (Eventually.of_forall fun T => by
      rw [← J.eigen_green he he, mul_div_cancel_left₀ _ hd])
  apply hn
  funext x
  have hr := (Complex.continuous_re.tendsto 0).comp ht
  have h := ge_of_tendsto hr
    ((eventually_ge_atTop (height x)).mono fun _ ht' => mass_lower_bound J φ x ht')
  have hz : ‖density J.w x * φ x‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact (mul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).resolve_left
    (density_ne J.pos x)

theorem nonreal_eigenvalue (hu : 1 < ‖u‖) (hi : u.im ≠ 0) : (eigenvalue u).im ≠ 0 := by
  have h := outside_norm hu
  have hp : 0 < Complex.normSq u := by linarith
  rw [eigenvalue, Complex.add_im, Complex.inv_im]
  intro he
  field_simp at he
  apply mul_ne_zero hi (sub_ne_zero.mpr h.ne')
  linear_combination he

theorem no_residual_eigenvector (hu : 1 < ‖u‖) (hi : u.im ≠ 0) (he : J.Eigen u φ)
    (hl : Memℓp (fun x => density J.w x * φ x) 2) : φ = 0 :=
  Classical.byContradiction fun hn => nonreal_eigenvalue hu hi (eigenvalue_real he hn hl)

end LanglandsAutomorphic.TraceMaassSelberg
