module

public import EHP.ExteriorUnitCover
public import EHP.ExteriorMultiplierNormalization
public import EHP.RadialShellMeasure
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section
noncomputable section

open Polynomial Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace EHP

/-- The real-linear correction used at the outer boundary of an annulus. -/
def exteriorAreaCorrection (k : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - k • Complex.conjLIE.toLinearEquiv.toLinearMap

theorem exteriorAreaCorrection_apply (k z : ℂ) :
    exteriorAreaCorrection k z = z - k * conj z := rfl

theorem exteriorAreaCorrection_det (k : ℂ) :
    LinearMap.det (exteriorAreaCorrection k) = 1 - ‖k‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    exteriorAreaCorrection_apply, Complex.normSq_apply]
  ring

/-- The maximum of the norm of a real-linear map on a polynomial sublevel
set can be bounded on its boundary. Every outward ray reaches that boundary. -/
theorem sublevel_linear_norm_le (p : ℂ[X]) (hn : 0<p.natDegree) (T B : ℝ) (hB : 0≤B)
    (G : ℂ →ₗ[ℝ] ℂ) (hboundary : ∀ z, ‖p.eval z‖=T → ‖G z‖≤B)
    (z : ℂ) (hz : ‖p.eval z‖≤T) : ‖G z‖≤B := by
  by_cases h : z=0
  · simpa [h] using hB
  have hnorm : Tendsto (fun t : ℝ => ‖t • z‖) atTop atTop := by
    apply Tendsto.congr' _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr h))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [Real.norm_eq_abs,abs_of_nonneg ht]
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hn) hnorm
  obtain ⟨t,ht1,ht2⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_ge_atTop T)).exists
  have hcont : Continuous (fun r : ℝ => ‖p.eval (r • z)‖) := by fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show T∈Icc _ _ from ⟨by simpa using hz,ht2⟩)
  have hb := hboundary _ he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans hb

/-- The Laurent expansion at infinity through its first negative power,
with a bound uniform on each outer circle. -/
theorem centered_exterior_boundary_remainder (g : ℂ → ℂ) (hga : AnalyticAt ℂ g 0)
    (hg0 : g 0=1) (hg1 : deriv g 0=0) :
    ∃ (a : ℂ) (B : ℝ), 0≤B ∧ ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖=R →
      ‖inverseFromMultiplier g w-w-a/w‖≤B/R^2 := by
  obtain ⟨A,hA,hTaylor⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 3
  let a := iteratedDeriv 2 g 0/2
  let B := ‖A 0‖+1
  have hrep : ∀ᶠ t in 𝓝 (0:ℂ), g t=1+a*t^2+t^3*A t ∧ ‖A t‖≤B := by
    filter_upwards [hTaylor,hA.continuousAt.norm.eventually_le_const
      (show ‖A 0‖<B by dsimp [B]; linarith)] with t ht hb
    refine ⟨?_,hb⟩
    simpa [Finset.sum_range_succ,iteratedDeriv_one,hg0,hg1,a,Nat.factorial_succ,
      mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hrep
  refine ⟨a,B,by dsimp [B]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (ε⁻¹),eventually_gt_atTop (0:ℝ)] with R hR hR0
  intro w hw
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hR0.ne')
  have hi : w⁻¹∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,norm_inv,hw]
    exact (inv_lt_comm₀ hR0 hε).mpr hR
  obtain ⟨eq,hb⟩ := he hi
  have heq : inverseFromMultiplier g w-w-a/w=A w⁻¹/w^2 := by
    rw [inverseFromMultiplier,eq]
    field_simp [hw0]; ring
  rw [heq,norm_div,norm_pow,hw]
  exact div_le_div_of_nonneg_right hb (sq_nonneg R)

theorem corrected_exterior_boundary_norm (a v w : ℂ) (R B : ℝ) (hR : 1≤R)
    (hB : 0≤B) (hw : ‖w‖=R) (he : ‖v-w-a/w‖≤B/R^2) :
    ‖exteriorAreaCorrection (a/(R:ℂ)^2) v‖ ≤ R+(B+‖a‖*(‖a‖+B))/R^2 := by
  have hpos : 0<R := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hpos.ne')
  have hr0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk : (a/(R:ℂ)^2)*conj w=a/w := by
    have hp : w*conj w=(R:ℂ)^2 := by simpa [hw] using Complex.mul_conj' w
    field_simp [hr0,hw0]
    linear_combination a*hp
  have hv : ‖v-w‖≤‖a‖+B := by
    have hi := norm_add_le (a/w) (v-w-a/w)
    rw [show a/w+(v-w-a/w)=v-w by ring,norm_div,hw] at hi
    exact hi.trans (add_le_add (div_le_self (norm_nonneg a) hR)
      (he.trans (div_le_self hB (one_le_pow₀ hR))))
  have hdiff : exteriorAreaCorrection (a/(R:ℂ)^2) v-w=
      (v-w-a/w)-(a/(R:ℂ)^2)*conj (v-w) := by
    rw [exteriorAreaCorrection_apply,map_sub,←hk]; ring
  have hi := norm_sub_le (v-w-a/w) ((a/(R:ℂ)^2)*conj (v-w))
  rw [←hdiff,norm_mul,norm_conj,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos] at hi
  have hi' := hi.trans (add_le_add he (mul_le_mul_of_nonneg_left hv (by positivity)))
  have htri := norm_add_le w (exteriorAreaCorrection (a/(R:ℂ)^2) v-w)
  rw [add_sub_cancel,hw] at htri
  calc
    _ ≤ R+(B/R^2+‖a‖/R^2*(‖a‖+B)) := htri.trans (add_le_add le_rfl hi')
    _ = _ := by ring

/-- The area of the sublevel set at radius R is at most π(R²+ε) for all
sufficiently large R. The real-linear correction removes the first Laurent
coefficient on the whole boundary, while its determinant differs from one
by order R⁻⁴. -/
theorem polynomial_sublevel_outer_area (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, (volume {z : ℂ | ‖p.eval z‖≤R^p.natDegree}).toReal ≤
      Real.pi*(R^2+ε) := by
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos hn]; exact hc
  have hg1 : deriv g 0=0 := by
    rw [(exterior_multiplier_derivative_zero p hp hn g hg0 hga hg).deriv,hnext]; simp
  obtain ⟨a,B,hB,hrest⟩ := centered_exterior_boundary_remainder g
    (hga _ (mem_ball_self zero_lt_one)) hg0 hg1
  let K := B+‖a‖*(‖a‖+B)
  have hK : 0≤K := by dsimp [K]; positivity
  let U := ‖a‖^2
  let G (t : ℝ) := 2*K*t+K^2*t^4+U*t^2+ε*U*t^4
  have ht : Tendsto (fun R : ℝ => G R⁻¹) atTop (𝓝 0) := by
    have hgc : Continuous G := by dsimp [G]; fun_prop
    simpa [G,Function.comp_def] using hgc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hu : Tendsto (fun R : ℝ => U*(R⁻¹)^4) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_mul U
  filter_upwards [hrest,eventually_gt_atTop (1:ℝ),ht.eventually_lt_const hε,
    hu.eventually_lt_const zero_lt_one] with R hre hR herr hU
  let k := a/(R:ℂ)^2
  let C := R+K/R^2
  have hR0 : 0<R := zero_lt_one.trans hR
  have hC : 0≤C := by dsimp [C]; positivity
  have hdet : LinearMap.det (exteriorAreaCorrection k)=1-U*(R⁻¹)^4 := by
    rw [exteriorAreaCorrection_det]
    simp only [k,U,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    ring
  have hdetpos : 0<1-U*(R⁻¹)^4 := by linarith
  have hbd (z : ℂ) (hz : ‖p.eval z‖=R^p.natDegree) : ‖exteriorAreaCorrection k z‖≤C := by
    have hz' : z∈{z : ℂ | ‖p.eval z‖=R^p.natDegree} := hz
    rw [exterior_inverse_level_image p hn _ (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg)
      (inverseFromMultiplier_power p g hg) R hR] at hz'
    obtain ⟨w,hw,rfl⟩ := hz'
    have hw' : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact corrected_exterior_boundary_norm a _ w R B hR.le hB hw' (hre w hw')
  have hsub : {z : ℂ | ‖p.eval z‖≤R^p.natDegree} ⊆ exteriorAreaCorrection k ⁻¹' closedBall 0 C :=
    fun z hz => mem_closedBall_zero_iff.mpr (sublevel_linear_norm_le p hn _ C hC _ hbd z hz)
  have hb := measure_mono (μ:=volume) hsub
  rw [volume.addHaar_preimage_linearMap (hdet ▸ hdetpos.ne') _, hdet,
    abs_of_pos (inv_pos.mpr hdetpos),Complex.volume_closedBall] at hb
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hdetpos.le),ENNReal.toReal_ofReal hC] at hreal
  have hnum : C^2 ≤ (R^2+ε)*(1-U*(R⁻¹)^4) := by
    have heq : C^2-(R^2+ε)*(1-U*(R⁻¹)^4)=G R⁻¹-ε := by
      dsimp only [C,G]; field_simp [hR0.ne']; ring
    linarith only [heq,herr]
  apply hreal.trans
  have hfrac := (div_le_iff₀ hdetpos).mpr hnum
  calc
    _ = Real.pi*(C^2/(1-U*(R⁻¹)^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le

end EHP
