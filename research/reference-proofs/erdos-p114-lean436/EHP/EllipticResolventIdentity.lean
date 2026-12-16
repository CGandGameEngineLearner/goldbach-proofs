module

public import EHP.EllipticIntegralBound

@[expose] public section
noncomputable section

open Complex Real Set MeasureTheory
open scoped ENNReal

namespace EHP

def pairStripDensity (t y θ : ℝ) : ℝ :=
  ‖Complex.sinh ((y:ℂ)+(θ:ℂ)*I)/2‖^2 *
    weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
      (ellipticMap ((y:ℂ)+(θ:ℂ)*I))

theorem elliptic_resolvent_section (t η σ y θ : ℝ) (ht : 0<t)
    (hη : ((1+t)/2)*η=(t-1)/2) (hσ : ((1+t)/2)*σ=Real.sqrt t)
    (hun : η^2+σ^2=1) (hy : 0<y) (hθ : θ∈Ioo (0:ℝ) Real.pi) :
    (∫⁻ φ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal
      ((Real.sin θ)^2*(Real.sin φ)^2/(Real.cosh y-(η*Real.cos θ+σ*Real.sin θ*Real.cos φ)))) =
      ENNReal.ofReal (Real.pi*((1+t)/(2*t))*pairStripDensity t y θ) := by
  let k := (1+t)/2
  let d := Real.cosh y-η*Real.cos θ
  let h := σ*Real.sin θ
  let z := ellipticMap ((y:ℂ)+(θ:ℂ)*I)
  let A := ‖z‖+t*‖z-1‖
  let B := ‖((t:ℂ)+1)*z-t‖
  have hk : 0<k := by dsimp [k]; positivity
  have hθs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hσ₀ : 0≤σ := by
    exact nonneg_of_mul_nonneg_right (by rw [hσ]; exact Real.sqrt_nonneg t) hk
  have hh : 0≤h := mul_nonneg hσ₀ hθs.le
  have htriangle : η*Real.cos θ+σ*Real.sin θ≤1 := by
    nlinarith only [hun,Real.sin_sq_add_cos_sq θ,sq_nonneg (η-Real.cos θ),sq_nonneg (σ-Real.sin θ)]
  have hd : |h|<d := by
    rw [abs_of_nonneg hh]
    dsimp only [h,d]
    linarith only [htriangle,Real.one_lt_cosh.mpr hy.ne']
  have hd₀ : 0<d := (abs_nonneg _).trans_lt hd
  have hA : A=k*d := by
    dsimp only [A,z,d]
    rw [(ellipticMap_norms y θ hy).1,(ellipticMap_norms y θ hy).2,mul_sub,←mul_assoc k η,hη]
    dsimp only [k]
    ring
  have hB : 0≤B := norm_nonneg _
  have hzi : 0<z.im := ellipticMap_im_pos (by simpa [ellipticStrip] using And.intro hy hθ)
  have hz₀ : z≠0 := by intro he; simp [he] at hzi
  have hz₁ : z-1≠0 := by intro he; rw [sub_eq_zero.mp he] at hzi; norm_num at hzi
  have hJ : pairStripDensity t y θ=A-B := by
    unfold pairStripDensity
    rw [elliptic_derivative_norm y θ hy]
    exact two_root_weighted_density t z hz₀ hz₁
  have hab : A^2-B^2=t*(Real.sin θ)^2 := elliptic_weighted_norm_identity t y θ hy
  have hkh : (k*h)^2=t*(Real.sin θ)^2 := by
    dsimp only [h]
    rw [←mul_assoc,hσ,mul_pow,Real.sq_sqrt ht.le]
  have hrad : d^2-h^2=(B/k)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero 2 hk.ne')]
    rw [hA] at hab
    nlinarith only [hab,hkh]
  have hsqrt : Real.sqrt (d^2-h^2)=B/k := by
    rw [hrad,Real.sqrt_sq (div_nonneg hB hk.le)]
  have hden : 0<d+B/k := add_pos_of_pos_of_nonneg hd₀ (div_nonneg hB hk.le)
  have hdB : d+B/k=(A+B)/k := by rw [hA]; field_simp [hk.ne']
  have hrel : (Real.sin θ)^2/(d+Real.sqrt (d^2-h^2)) =
      ((1+t)/(2*t))*pairStripDensity t y θ := by
    rw [hsqrt,hJ,show (1+t)/(2*t)=k/t by dsimp only [k]; ring]
    symm
    apply (eq_div_iff hden.ne').mpr
    rw [hdB]
    calc
      (k/t)*(A-B)*((A+B)/k) = (A^2-B^2)/t := by field_simp [hk.ne',ht.ne']; ring
      _ = (Real.sin θ)^2 := by rw [hab]; field_simp
  have he (φ : ℝ) : (Real.sin θ)^2*(Real.sin φ)^2/
      (Real.cosh y-(η*Real.cos θ+σ*Real.sin θ*Real.cos φ)) =
      (Real.sin θ)^2*((Real.sin φ)^2/(d-h*Real.cos φ)) := by
    dsimp only [d,h]
    ring
  simp_rw [he,ENNReal.ofReal_mul (sq_nonneg (Real.sin θ))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_sin_sq_div_affine_cos _ _ hd,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  calc
    _ = Real.pi*((Real.sin θ)^2/(d+Real.sqrt (d^2-h^2))) := by ring
    _ = _ := by rw [hrel]; ring

end EHP
