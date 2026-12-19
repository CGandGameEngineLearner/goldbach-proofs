module

public import EHP.Deformation.ImaginaryMobius
public import EHP.Deformation.MobiusTargetIntegral
public import EHP.ExteriorCompositionArea

@[expose] public section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP

private def shiftedSquare (c : ℂ) : ℂ[X] := X^2 - C c

private theorem shiftedSquare_monic (c : ℂ) : (shiftedSquare c).Monic :=
  monic_X_pow_sub_C c (by decide)

private theorem shiftedSquare_degree (c : ℂ) : (shiftedSquare c).natDegree = 2 :=
  natDegree_X_pow_sub_C c

private theorem shiftedSquare_eval (c z : ℂ) : (shiftedSquare c).eval z = z^2-c := by
  simp [shiftedSquare]

private theorem shiftedSquare_critical (c z : ℂ) (h : (shiftedSquare c).derivative.eval z = 0) :
    z=0 := by
  simpa [shiftedSquare,derivative_pow] using h

private def chebyshevFourMonic : ℂ[X] :=
  (shiftedSquare (1/8)).comp (shiftedSquare (1/2))

/-- The monic polynomial obtained by dividing the eighth Chebyshev polynomial by 128. -/
private def chebyshevEightMonic : ℂ[X] :=
  (shiftedSquare (1/128)).comp chebyshevFourMonic

private theorem chebyshevEight_monic_degree :
    chebyshevEightMonic.Monic ∧ chebyshevEightMonic.natDegree=8 := by
  have hd : chebyshevFourMonic.natDegree=4 := by
    norm_num [chebyshevFourMonic,natDegree_comp,shiftedSquare_degree]
  have hm : chebyshevFourMonic.Monic :=
    (shiftedSquare_monic _).comp (shiftedSquare_monic _) (by rw [shiftedSquare_degree]; decide)
  exact ⟨(shiftedSquare_monic _).comp hm (by omega),
    by norm_num [chebyshevEightMonic,natDegree_comp,shiftedSquare_degree,hd]⟩

private theorem chebyshevEight_critical_bound (z : ℂ)
    (h : chebyshevEightMonic.derivative.eval z=0) : ‖chebyshevEightMonic.eval z‖≤1/128 := by
  rw [chebyshevEightMonic,derivative_comp,eval_mul,eval_comp] at h
  have hz : z=0 ∨ (shiftedSquare (1/2)).eval z=0 ∨ chebyshevFourMonic.eval z=0 := by
    rcases mul_eq_zero.mp h with h | h
    · rw [chebyshevFourMonic,derivative_comp,eval_mul,eval_comp] at h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (shiftedSquare_critical _ _ h)
      · exact Or.inr (Or.inl (shiftedSquare_critical _ _ h))
    · exact Or.inr (Or.inr (shiftedSquare_critical _ _ h))
  rcases hz with rfl | h₂ | h₄
  · norm_num [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,chebyshevFourMonic,eval_comp,h₂]
    norm_num [shiftedSquare_eval,norm_div]
  · rw [chebyshevEightMonic,eval_comp,h₄]
    norm_num [shiftedSquare_eval,norm_div]

private def doubleAngle (z : ℂ) : ℂ := 2*z^2-1

private theorem doubleAngle_error (z : ℂ) (r e : ℝ)
    (hr : |r|≤1) (he : 0≤e) (hz : ‖z-(r:ℂ)‖≤e) :
    |2*r^2-1|≤1 ∧
      ‖doubleAngle z-((2*r^2-1:ℝ):ℂ)‖≤2*e*(2+e) := by
  have hr₂ := mul_self_le_mul_self (abs_nonneg r) hr
  rw [←sq, sq_abs] at hr₂
  have hzn : ‖z‖≤e+1 := calc
    ‖z‖ ≤ ‖z-(r:ℂ)‖ + ‖(r:ℂ)‖ := by rw [add_comm]; exact norm_le_insert' z (r:ℂ)
    _ ≤ e+1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add hz hr
  have hplus : ‖z+(r:ℂ)‖≤2+e := calc
    ‖z+(r:ℂ)‖ ≤ ‖z‖+‖(r:ℂ)‖ := norm_add_le _ _
    _ ≤ 2+e := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg r],by nlinarith⟩,?_⟩
  have hid : doubleAngle z-((2*r^2-1:ℝ):ℂ) = 2*(z-(r:ℂ))*(z+(r:ℂ)) := by
    push_cast
    unfold doubleAngle
    ring
  rw [hid,norm_mul,norm_mul,Complex.norm_ofNat]
  gcongr

private theorem mobius_imaginary_real_distance (τ r : ℝ) (ht : 0≤τ) (hr : |r|≤1) :
    ‖mobius ((τ:ℂ)*I) (r:ℂ)-(r:ℂ)‖≤τ := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have hid : z-(r:ℂ)=(τ:ℂ)*I*(r:ℂ)*z := by
    have hden : z*(1-(τ:ℂ)*I*(r:ℂ))=(r:ℂ) :=
      div_mul_cancel₀ _ (imaginary_mobius_real_no_pole τ r)
    linear_combination hden
  change ‖z-(r:ℂ)‖≤τ
  have hz : ‖z‖≤1 := (norm_mobius_imaginary_real_le τ r).trans hr
  rw [hid,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  calc
    τ * |r| * ‖z‖ ≤ τ*1*1 := by gcongr
    _ = τ := by ring

private theorem chebyshevEight_moved_bound (τ r : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hr : |r|≤1) : ‖chebyshevEightMonic.eval (mobius ((τ:ℂ)*I) (r:ℂ))‖≤1/64 := by
  let z := mobius ((τ:ℂ)*I) (r:ℂ)
  have he₀ : ‖z-(r:ℂ)‖≤1/100 := (mobius_imaginary_real_distance τ r ht hr).trans ht₁
  obtain ⟨hr₂,he₂⟩ := doubleAngle_error z r (1/100) hr (by norm_num) he₀
  obtain ⟨hr₄,he₄⟩ := doubleAngle_error (doubleAngle z) _ (1/24) hr₂ (by norm_num)
    (he₂.trans (by norm_num))
  obtain ⟨hr₈,he₈⟩ := doubleAngle_error (doubleAngle (doubleAngle z)) _ (1/5) hr₄ (by norm_num)
    (he₄.trans (by norm_num))
  let y : ℂ := doubleAngle (doubleAngle (doubleAngle z))
  have hy : ‖y‖≤2 := by
    have ht := norm_le_insert' y (((2*(2*(2*r^2-1)^2-1)^2-1:ℝ)):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at ht
    dsimp only [y] at ht ⊢
    linarith only [ht,hr₈,he₈]
  change ‖chebyshevEightMonic.eval z‖≤1/64
  have hid : chebyshevEightMonic.eval z = y/128 := by
    simp only [chebyshevEightMonic,chebyshevFourMonic,eval_comp,shiftedSquare_eval,y,doubleAngle]
    ring
  rw [hid,norm_div,Complex.norm_ofNat]
  linarith

/-- On the image of the real unit interval under the imaginary Möbius
flow, a degree-eight Chebyshev polynomial bounds the exterior inverse
coefficients on the scale 3/5 for all parameters up to 1/100. -/
theorem moved_interval_exterior_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (τ : ℝ) (ht : 0≤τ) (ht₁ : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧
      p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1<p.natDegree) :
    let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let Q := chebyshevEightMonic
  obtain ⟨hQ,hdQ⟩ := chebyshevEight_monic_degree
  let a := (3/5:ℝ)^((p.natDegree:ℝ)⁻¹)
  have han : a^p.natDegree=3/5 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  apply exterior_area_of_target_composition p Q hp hQ hn (by dsimp [Q]; omega) hc a
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
    _ g hg0 hga hg N hN
  intro ζ hζ
  rw [Nat.mul_comm Q.natDegree p.natDegree,pow_mul,han,show Q.natDegree=8 from hdQ]
  change ((Q.comp p).derivative.eval ζ)=0 at hζ
  rw [derivative_comp,eval_mul,eval_comp] at hζ
  rw [eval_comp]
  rcases mul_eq_zero.mp hζ with hζ | hζ
  · obtain ⟨r,hr,hrv⟩ := hcv ζ hζ
    rw [hrv]
    exact (chebyshevEight_moved_bound τ r ht ht₁ hr).trans (by norm_num)
  · exact (chebyshevEight_critical_bound _ hζ).trans (by norm_num)

end EHP
