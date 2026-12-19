module

public import EHP.UnitCircleProbability
public import EHP.Deformation.CircleLineLimit
public import EHP.Deformation.NormalizedLengthMeasurable
public import EHP.Deformation.NegativeBoundaryMass

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace EHP

def boundaryRadius (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

theorem boundaryRadius_mem (k : ℕ) : boundaryRadius k ∈ Ioo (0 : ℝ) 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdiv : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  constructor <;> dsimp only [boundaryRadius] <;> linarith

theorem tendsto_boundaryRadius : Tendsto boundaryRadius atTop (𝓝[Ioo (0 : ℝ) 1] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall boundaryRadius_mem⟩
  have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  simpa only [boundaryRadius, Nat.cast_add, Nat.cast_ofNat, Function.comp_apply, sub_zero] using!
    (tendsto_const_nhds (x := (1 : ℝ))).sub H

def normalizedLengthDeficit (n : ℕ) (F : ℂ → ℂ[X]) (r : ℝ) (ξ : ℂ) : ℝ :=
  (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
    ((length (model n)).toReal -
      (length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal)

/-- A measurable boundary function, identified with the geometric affine
line deficit outside the finite set of pole directions below. -/
def boundaryLineDeficit (n : ℕ) (F : ℂ → ℂ[X]) (ξ : ℂ) : ℝ≥0∞ :=
  liminf (fun k => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ)) atTop

theorem ae_unitCircle_pole_free (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    ∀ᵐ ξ ∂unitCircleProbability, ‖ξ‖ = 1 ∧
      ∀ ζ, IsCriticalPoint p ζ → 1 - ξ * p.eval ζ ≠ 0 := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hbad := (criticalValues_finite p hn).image conj
  have havoid := hbad.countable.ae_notMem
    ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))
  apply Measure.ae_smul_measure
  filter_upwards [havoid, ae_restrict_mem isClosed_sphere.measurableSet] with ξ hξ hu
  refine ⟨by simpa only [mem_sphere, dist_zero_right] using hu, ?_⟩
  intro ζ hζ hpole
  have hprod : ξ * p.eval ζ = 1 := (sub_eq_zero.mp hpole).symm
  have hv : p.eval ζ * conj (p.eval ζ) = 1 := unit_mul_conj _ (hcv ζ hζ)
  have he : ξ = conj (p.eval ζ) := by
    calc
      ξ = ξ * (p.eval ζ * conj (p.eval ζ)) := by rw [hv, mul_one]
      _ = (ξ * p.eval ζ) * conj (p.eval ζ) := by ring
      _ = conj (p.eval ζ) := by rw [hprod, one_mul]
  exact hξ ⟨p.eval ζ, ⟨ζ, hζ, rfl⟩, he.symm⟩

theorem aemeasurable_normalizedLengthDeficit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (normalizedLengthDeficit n F r) unitCircleProbability := by
  have H := (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr hr1).smul_measure
    (ENNReal.ofReal (2 * Real.pi))⁻¹
  exact aemeasurable_const.mul (aemeasurable_const.sub H.ennreal_toReal)

theorem aemeasurable_boundaryLineDeficit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    AEMeasurable (boundaryLineDeficit n F) unitCircleProbability := by
  exact AEMeasurable.liminf (fun k =>
    (aemeasurable_normalizedLengthDeficit n hn F hF hder hcv (boundaryRadius k)
      (boundaryRadius_mem k).1.le (boundaryRadius_mem k).2).ennreal_ofReal)

theorem boundaryLineDeficit_identification (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      (∀ ζ, IsCriticalPoint p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ)) ∧
      boundaryLineDeficit n F ξ = ENNReal.ofReal (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ))) ∧
      Tendsto (fun k => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
        atTop (𝓝 (boundaryLineDeficit n F ξ)) := by
  obtain ⟨p, hp, hd, hc, _hcoeff, hline, hlim⟩ :=
    exists_mobius_boundary_length_limit n hn F hF hder hcv ξ hξ hpole
  have H := (radial_normalized_mobius_length_limit n F ξ hξ _ hlim).comp tendsto_boundaryRadius
  have H' : Tendsto (fun k => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
      atTop (𝓝 (ENNReal.ofReal (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ))))) := by
    simpa only [normalizedLengthDeficit, Function.comp_apply] using!
      (ENNReal.continuous_ofReal.tendsto _).comp H
  have he : boundaryLineDeficit n F ξ =
      ENNReal.ofReal (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ))) := H'.liminf_eq
  exact ⟨p, hp, hd, hc, hline, he, by rwa [he]⟩

theorem ae_tendsto_boundaryLineDeficit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    ∀ᵐ ξ ∂unitCircleProbability,
      Tendsto (fun k => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
        atTop (𝓝 (boundaryLineDeficit n F ξ)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  filter_upwards [ae_unitCircle_pole_free (F 0) (by rw [(hF 0 h0).2.1]; omega) hcv] with ξ hξ
  obtain ⟨p, hp, hd, hc, hl, he, ht⟩ := boundaryLineDeficit_identification n hn F hF hder hcv ξ hξ.1 hξ.2
  exact ht

theorem tendsto_negative_boundary_average (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    Tendsto (fun k => ∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F (boundaryRadius k) ξ)
      ∂unitCircleProbability) atTop (𝓝 0) := by
  have H := (tendsto_negative_boundary_mass n hn F hF hder hcv).comp tendsto_boundaryRadius
  have H' := ENNReal.Tendsto.const_mul H
    (Or.inr (by simpa using Real.pi_pos : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤))
  simp only [mul_zero] at H'
  apply H'.congr'
  apply Eventually.of_forall
  intro k
  dsimp only [Function.comp_apply]
  rw [lintegral_unitCircleProbability]
  congr 1
  apply setLIntegral_congr_fun isClosed_sphere.measurableSet
  intro ξ _
  dsimp only [normalizedLengthDeficit, Function.comp_apply]
  ring

end EHP
