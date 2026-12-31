import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.TorusAvg
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.CircleLimit
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.TriParseval
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.TriangularTheta
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbEntire
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbJensen

noncomputable section
namespace GLim.Tri
open MeasureTheory UnitAddTorus Filter Topology Real
open scoped Real


def curve (r t : ℝ) := translate (circleMap 0 r t)

lemma curve_cont (r : ℝ) : Continuous (curve r) :=
  continuous_translate.comp (by fun_prop : Continuous (circleMap 0 r))

lemma char_integral (n : Fin 2 → ℤ) (r : ℝ) :
    1 - (∫ t, mFourier n (curve r t) ∂ν).re =
      r^2 * ∫ t, quotAngle (dual (n 0,n 1)) r t ∂ν := by
  have hi : Integrable (fun t => mFourier n (curve r t)) ν :=
    phase_int ((mFourier n).continuous.comp (curve_cont r))
  have hj : Integrable (fun t => (mFourier n (curve r t)).re) ν :=
    phase_int (Complex.continuous_re.comp ((mFourier n).continuous.comp (curve_cont r)))
  have he : (∫ t, mFourier n (curve r t) ∂ν).re = ∫ t, (mFourier n (curve r t)).re ∂ν :=
    (Complex.reCLM.integral_comp_comm hi).symm
  rw [he,← integral_const_mul]
  have heq (t : ℝ) : r^2 * quotAngle (dual (n 0,n 1)) r t =
      1 - (mFourier n (curve r t)).re := by
    rw [curve,char_circle,cos_identity]
    rfl
  simp_rw [heq]
  rw [integral_sub (integrable_const _) hj]
  simp

lemma coefficient {W : (UnitAddTorus (Fin 2)) → ℝ} (hc : Continuous W)
    (hm : ∀ r : ℝ, 0 < r → ∀ x, W x ≤ avgW (curve r) W x + r^2/2)
    (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    ‖mFourierCoeff (fun x => (W x : ℂ)) n‖ ≤ 1/(2*π*b*‖dual (n 0,n 1)‖^2) := by
  have hn' : (n 0,n 1) ≠ (0,0) := by
    intro h
    apply hn
    have hh := Prod.mk.inj h
    funext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  have hb := bPositive
  have hu := dual_pos hn'
  let A := ‖mFourierCoeff (fun x => (W x : ℂ)) n‖
  have he : π*b*‖dual (n 0,n 1)‖^2 * A ≤ 1/2 := by
    refine le_of_tendsto ((angle_limit (dual (n 0,n 1))).mul_const A) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := submean_coeff hc (curve_cont r) hn (hm r hr)
    rw [char_integral,mul_assoc] at h
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (sq_pos_of_pos hr)
  rw [le_div_iff₀ (by positivity)]
  unfold A at he
  linarith

theorem upper : Power.Upper D := by
  obtain ⟨V,hc,hp,h⟩ := theta_state
  have hv (x : (UnitAddTorus (Fin 2))) : 0 ≤ V x := by
    obtain ⟨F,_,he⟩ := h x
    have he₀ := he 0
    rw [translate_zero,add_zero] at he₀
    exact he₀ ▸ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hb (t : ℝ) (ht : 0 < t) :
      (∫ x, (log (max t (V x)) - ∫ y, log (max t (V y)))^2) ≤ D := by
    let W := fun x => log (max t (V x))
    have hw : Continuous W := (continuous_const.max hc).log
      (fun _ => (lt_max_of_lt_left ht).ne')
    apply coeff_variance W hw
    apply coefficient hw
    intro r hr x
    obtain ⟨F,hf,he⟩ := h x
    have h₀ : ‖F 0‖ = V x := by simpa [translate_zero] using he 0
    have hj := Perturbation.jensen_clamp hf hr ht
    simp_rw [h₀,he,Real.circleAverage_def] at hj
    rw [avgW,on_phase]
    exact hj
  obtain ⟨c,hz,hi,hd⟩ := log_moment V hc hv hp hb
  obtain ⟨A,hA⟩ := (isCompact_univ.image hc).bddAbove
  have hm (x : (UnitAddTorus (Fin 2))) : V x ≤ A := hA ⟨x,Set.mem_univ _,rfl⟩
  let shift := fun p : (UnitAddTorus (Fin 2)) × ℂ => p.1 + translate p.2
  have hs : Measurable shift :=
    (continuous_fst.add (continuous_translate.comp continuous_snd)).measurable
  have ht (z : ℂ) : MeasurePreserving (fun a => shift (a,z)) volume volume :=
    measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin 2))) (translate z)
  exact (Perturbation.centered_sections ((hv 0).trans (hm 0)) hc.measurable hz hi hd hs ht h hm).upper

end GLim.Tri
end
