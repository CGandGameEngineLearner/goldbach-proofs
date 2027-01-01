import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinTaylor

noncomputable section
namespace GSQ
open Set
open scoped ComplexConjugate RealInnerProductSpace

theorem spin_components (p : ℂ) {d : ℂ} (hd : d ≠ 0) :
    2 * ⟪p,d⟫^2 / ‖d‖^2 = ‖p‖^2 +
      (p^2).re * ((1:ℂ) * conj d ^ 2).re / ‖d‖^2 +
      (p^2).im * (Complex.I * conj d ^ 2).re / ‖d‖^2 := by
  rw [spin_decomp p hd,spin,spin,mul_div_assoc,mul_div_assoc]

lemma spin_rem_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (ξ d : ℂ),
      |s| ≤ 1/4 → ‖ξ‖ ≤ 1 → ‖d‖ = 1 → |spinRem s ξ d| ≤ C := by
  let K := Metric.closedBall (0:ℝ) (1/4) ×ˢ
    Metric.closedBall (0:ℂ) 1 ×ˢ Metric.sphere (0:ℂ) 1
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  have hs : K ⊆ spinDomain := by
    rintro ⟨s,ξ,d⟩ ⟨h₁,h₂,h₃⟩
    have hd : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp h₃
    refine ⟨?_,norm_pos_iff.mp (by rw [hd]; norm_num)⟩
    change ‖(s:ℂ)*ξ‖ < 1
    rw [norm_mul,Complex.norm_real]
    have ht : ‖s‖ ≤ 1/4 := mem_closedBall_zero_iff.mp h₁
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp h₂)).trans_lt
      (ht.trans_lt (by norm_num))
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (spinRem_on.continuousOn.mono hs)
  refine ⟨1+|M|,by positivity,?_⟩
  intro s ξ d hs' hξ hd
  have h : (s,ξ,d) ∈ K := ⟨mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs]),
    mem_closedBall_zero_iff.mpr hξ,mem_sphere_zero_iff_norm.mpr hd⟩
  exact (hm _ h).trans ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))

theorem ellL_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ η d : ℂ, ‖η‖ ≤ 1/4 →
      |ellL η d - 2*spin η d| ≤ C * ‖η‖^2 := by
  obtain ⟨C,hC,hb⟩ := spin_rem_bound
  refine ⟨C,hC,?_⟩
  intro η d hη
  by_cases hd : d = 0
  · subst d
    simp only [ellL,spin_zero,map_zero,sub_self,mul_zero,abs_zero]
    positivity
  by_cases he : η = 0
  · simp [he,ellL_zero,spin]
  have hn : ellDir d ≠ 0 := norm_pos_iff.mp (by rw [ellDir_unit hd]; norm_num)
  have hm : ‖(‖η‖:ℂ) * ellDir η‖ < 1 := by rw [ellDir_mul he]; linarith
  have hh := ellL_taylor hm hn
  have hl := ellL_scale (norm_pos_iff.mpr hd) (show ‖η‖ < 1 by linarith) hn
  have hs := spin_scale (norm_ne_zero_iff.mpr hd) η (ellDir d)
  rw [ellDir_mul hd] at hl hs
  have hξ := spin_left_scale ‖η‖ (ellDir η) (ellDir d)
  rw [ellDir_mul he] at hξ hh
  rw [hl,hs,hh,hξ,← mul_assoc,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (sq_nonneg ‖η‖),mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (hb _ _ _ (by rwa [abs_norm]) (ellDir_unit he).le (ellDir_unit hd)) (sq_nonneg _)

end GSQ
