import Mathlib

namespace GeoSlowFieldRefuteAux

private theorem analytic_zero {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : ContDiff ℝ ⊤ f) (hz : ∀ w : ℂ, t < dist w z → f w = 0) :
    ∀ w : ℂ, f w = 0 := by
  have ha : AnalyticOnNhd ℝ f Set.univ := contDiff_omega_iff_analyticOnNhd.mp hf
  have ha0 : AnalyticOnNhd ℝ (fun _ : ℂ => (0 : ℂ)) Set.univ := analyticOnNhd_const
  let w0 : ℂ := z + ((max t 0 + 1 : ℝ) : ℂ)
  have hw0 : t < dist w0 z := by
    have h1 : dist w0 z = ‖((max t 0 + 1 : ℝ) : ℂ)‖ := by simp [w0, dist_eq_norm]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left t 0]
  have hopen : IsOpen {w : ℂ | t < dist w z} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hev : f =ᶠ[nhds w0] (fun _ : ℂ => (0 : ℂ)) := by
    filter_upwards [hopen.mem_nhds hw0] with w hw
    exact hz w hw
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq ha0 isPreconnected_univ
    (Set.mem_univ w0) hev
  intro w
  exact heq (Set.mem_univ w)

private theorem cont_dir {a : ℂ → ℝ} (ha : ContDiff ℝ ⊤ a) (v : ℂ) :
    Continuous (fun w : ℂ => deriv (fun t : ℝ => a (w + v * (t : ℂ))) 0) := by
  have hfd : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  have hd : ∀ w : ℂ, deriv (fun t : ℝ => a (w + v * (t : ℂ))) 0 = fderiv ℝ a w v := by
    intro w
    let L : ℝ → ℂ := fun t => w + v * (t : ℂ)
    have hL : HasDerivAt L v 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
        Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
      have h1 : HasDerivAt (fun t : ℝ => v * (t : ℂ)) (v * 1) 0 := h0.const_mul v
      rw [mul_one] at h1
      exact h1.const_add w
    have hL0 : L 0 = w := by simp [L]
    have hfa : HasFDerivAt a (fderiv ℝ a (L 0)) (L 0) :=
      (ha.differentiable (by simp) (L 0)).hasFDerivAt
    have hc : HasDerivAt (a ∘ L) (fderiv ℝ a (L 0) v) 0 := hfa.comp_hasDerivAt 0 hL
    have hderiv : deriv (a ∘ L) 0 = fderiv ℝ a (L 0) v := hc.deriv
    rw [hL0] at hderiv
    exact hderiv
  have heq : (fun w : ℂ => deriv (fun t : ℝ => a (w + v * (t : ℂ))) 0) =
      (fun w : ℂ => fderiv ℝ a w v) := funext hd
  rw [heq]
  exact hfd.clm_apply continuous_const

private theorem cont_B {a1 a2 : ℂ → ℝ}
    (h1 : ContDiff ℝ ⊤ a1) (h2 : ContDiff ℝ ⊤ a2) :
    Continuous (fun w : ℂ =>
      deriv (fun t : ℝ => a2 (w + (t : ℂ))) 0 -
      deriv (fun t : ℝ => a1 (w + Complex.I * (t : ℂ))) 0) := by
  have c2 : Continuous (fun w : ℂ => deriv (fun t : ℝ => a2 (w + (t : ℂ))) 0) := by
    have := cont_dir h2 1
    simpa only [one_mul] using this
  have c1 : Continuous (fun w : ℂ => deriv (fun t : ℝ => a1 (w + Complex.I * (t : ℂ))) 0) :=
    cont_dir h1 Complex.I
  exact c2.sub c1

private theorem local_bound {z : ℂ} {r : ℝ} {V1 : ℂ → ℂ} {V21 V22 : ℂ → ℝ}
    (hV1 : ContDiff ℝ ⊤ V1) (hV21 : ContDiff ℝ ⊤ V21) (hV22 : ContDiff ℝ ⊤ V22)
    (ht : ∃ t : ℝ, ∀ w : ℂ, t < dist w z → V1 w = 0) :
    (∫ _w in Metric.ball z r, (1 / 8 : ℝ)) ≤
    (∫ w in Metric.ball z r,
      ((‖deriv (fun t : ℝ => V1 (w + (t : ℂ))) 0 - Complex.I * (V21 w : ℂ) * V1 w‖ ^ 2 +
        ‖deriv (fun t : ℝ => V1 (w + Complex.I * (t : ℂ))) 0 - Complex.I * (V22 w : ℂ) * V1 w‖ ^ 2 +
        (deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 - deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) ^ 2 +
        1 * (1 - ‖V1 w‖ ^ 2) ^ 2 / 4) / 2 -
        0 * (deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 - deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0))) := by
  obtain ⟨t, hzt⟩ := ht
  have hz : ∀ w : ℂ, V1 w = 0 := analytic_zero hV1 hzt
  have hB : Continuous (fun w : ℂ =>
      deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 -
      deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) := cont_B hV21 hV22
  have hfun : (fun w : ℂ =>
      ((‖deriv (fun t : ℝ => V1 (w + (t : ℂ))) 0 - Complex.I * (V21 w : ℂ) * V1 w‖ ^ 2 +
        ‖deriv (fun t : ℝ => V1 (w + Complex.I * (t : ℂ))) 0 - Complex.I * (V22 w : ℂ) * V1 w‖ ^ 2 +
        (deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 - deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) ^ 2 +
        1 * (1 - ‖V1 w‖ ^ 2) ^ 2 / 4) / 2 -
        0 * (deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 - deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0))) =
      (fun w : ℂ => ((deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 -
        deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) ^ 2 + 1 / 4) / 2) := by
    funext w
    have h0 : V1 w = 0 := hz w
    have h1 : (fun t : ℝ => V1 (w + (t : ℂ))) = fun _ => 0 := funext fun _ => hz _
    have h2 : (fun t : ℝ => V1 (w + Complex.I * (t : ℂ))) = fun _ => 0 := funext fun _ => hz _
    rw [h0, h1, h2]
    norm_num
  rw [hfun]
  have hU_int : MeasureTheory.IntegrableOn (fun _ : ℂ => (1 / 8 : ℝ)) (Metric.ball z r) :=
    MeasureTheory.integrableOn_const (by exact MeasureTheory.measure_ball_lt_top.ne)
  have hcont : Continuous (fun w : ℂ => ((deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 -
      deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) ^ 2 + 1 / 4) / 2) :=
    ((hB.pow 2).add continuous_const).div_const 2
  have hV_int : MeasureTheory.IntegrableOn (fun w : ℂ => ((deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 -
      deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0) ^ 2 + 1 / 4) / 2) (Metric.ball z r) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      Metric.ball_subset_closedBall
  refine MeasureTheory.setIntegral_mono hU_int hV_int ?_
  intro w
  dsimp only
  nlinarith [sq_nonneg (deriv (fun t : ℝ => V22 (w + (t : ℂ))) 0 -
    deriv (fun t : ℝ => V21 (w + Complex.I * (t : ℂ))) 0)]

private theorem ball_const_pos : 0 < ∫ _z in Metric.ball (0 : ℂ) 2, (1 / 8 : ℝ) := by
  simp only [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, smul_eq_mul]
  have hvol : 0 < (MeasureTheory.volume (Metric.ball (0 : ℂ) 2)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ 0 (by norm_num)).ne'
      MeasureTheory.measure_ball_lt_top.ne
  exact mul_pos hvol (by norm_num)

private theorem exists_big_R {C c : ℝ} (hc : 0 < c) {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 40 ≤ R ∧ C * (R ^ 2 * Real.exp (-c * 1 * R)) < p := by
  have htend : Filter.Tendsto (fun R : ℝ => C * (R ^ 2 * Real.exp (-c * 1 * R)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun R : ℝ => R ^ (2 : ℝ) * Real.exp (-(c * 1) * R))
        Filter.atTop (nhds 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (c * 1) (by linarith)
    have h2 : Filter.Tendsto (fun R : ℝ => R ^ 2 * Real.exp (-c * 1 * R))
        Filter.atTop (nhds 0) := by
      refine h1.congr fun R => ?_
      rw [Real.rpow_two R]
      ring_nf
    simpa using h2.const_mul C
  exact ((Filter.eventually_ge_atTop (40 : ℝ)).and
    (htend.eventually (gt_mem_nhds hp))).exists

end GeoSlowFieldRefuteAux

theorem Conjectures.Cuts.Refute2a3f8924912446799006c5ea : ¬ (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let core := fun (U : Field) => ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖U.1 z‖ = 1 ∧ X U z = 0 ∧ Y U z = 0 ∧ B U z = 0
let beta := fun (s : ℝ) => sInf {q : ℝ | ∃ m : ℤ, 0 < m ∧ ∃ U : Field, ok U ∧ core U ∧ deg U = (m:ℝ) ∧ q = en s U/(2*Real.pi*(m:ℝ))}
let gibbs := fun (s : ℝ) (h : ℂ → ℝ) (z : ℂ) (r : ℝ) (U : Field) =>
 ∫ w in Metric.ball z r, dens s U w-h w*B U w
let outside := fun (z : ℂ) (r : ℝ) (U V : Field) =>
 ∃ (t : ℝ) (g : ℂ → ℂ), 0 < t ∧ t < r ∧
 ContDiffOn ℝ ⊤ g {w | t < dist w z} ∧ ∀ w : ℂ, t < dist w z →
 ‖g w‖ = 1 ∧ V.1 w = g w*U.1 w ∧
 V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w)*deriv (fun a : ℝ => g (w+(a:ℂ))) 0).im ∧
 V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w)*deriv (fun a : ℝ => g (w+Complex.I*(a:ℂ))) 0).im
let localMin := fun (s : ℝ) (h : ℂ → ℝ) (U : Field) => ∀ (z : ℂ) (r : ℝ) (V : Field),
 0 < r → ok V → outside z r U V → gibbs s h z r U ≤ gibbs s h z r V
∀ s : ℝ, 1 ≤ s → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 40 ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ x : ℂ, ∀ h : ℂ → ℝ, ContDiff ℝ ⊤ h → ∀ h₀ : ℝ, |h₀| ≤ (1-δ)*beta s →
 (∀ z : ℂ, dist z x ≤ R → |h z-h₀| ≤ δ/8) →
 (∀ z : ℂ, dist z x ≤ R → Real.sqrt ((dx h z)^2+(dy h z)^2) ≤ ε) →
 ∀ U : Field, ok U → localMin s h U →
 (∫ z in Metric.ball x 2, dens s U z) ≤ C*(R^2*Real.exp (-c*δ*R)+ε^2*(δ⁻¹)*(δ⁻¹)*(δ⁻¹)*(δ⁻¹)))) := by
  intro H
  obtain ⟨C, c, _, hc, hmain⟩ := H 1 le_rfl
  obtain ⟨R, hR40, hRlt⟩ := GeoSlowFieldRefuteAux.exists_big_R (C := C) hc
    GeoSlowFieldRefuteAux.ball_const_pos
  have hres := hmain R hR40 1 zero_lt_one le_rfl 0 le_rfl zero_le_one 0
    (fun _ => 0) contDiff_const 0 (by simp) (fun _ _ => by norm_num) (fun _ _ => by simp)
    (fun _ => 0, fun _ => 0, fun _ => 0)
    ⟨contDiff_const, contDiff_const, contDiff_const⟩
    (fun z r V _ hV hout => by
      obtain ⟨t, g, _, _, _, hg⟩ := hout
      have h0 : ∀ w : ℂ, t < dist w z → V.1 w = 0 := fun w hw => by
        simpa using (hg w hw).2.1
      have hle := GeoSlowFieldRefuteAux.local_bound (r := r) hV.1 hV.2.1 hV.2.2 ⟨t, h0⟩
      convert hle using 2
      norm_num)
  have hlhs : (∫ z in Metric.ball (0 : ℂ) 2,
      (‖deriv (fun t : ℝ => (0 : ℂ)) 0 - Complex.I * ((0 : ℝ) : ℂ) * (0 : ℂ)‖ ^ 2 +
        ‖deriv (fun t : ℝ => (0 : ℂ)) 0 - Complex.I * ((0 : ℝ) : ℂ) * (0 : ℂ)‖ ^ 2 +
        (deriv (fun t : ℝ => (0 : ℝ)) 0 - deriv (fun t : ℝ => (0 : ℝ)) 0) ^ 2 +
        1 * (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 / 4) / 2) =
      ∫ _z in Metric.ball (0 : ℂ) 2, (1 / 8 : ℝ) := by
    congr 1
    funext _
    norm_num
  dsimp only at hres
  rw [hlhs] at hres
  have hrhs : C * (R ^ 2 * Real.exp (-c * 1 * R) + 0 ^ 2 * 1⁻¹ * 1⁻¹ * 1⁻¹ * 1⁻¹) =
      C * (R ^ 2 * Real.exp (-c * 1 * R)) := by ring
  rw [hrhs] at hres
  linarith
