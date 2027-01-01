import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialSmoothMain
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialStrictPos
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetPushforwardAux

/-!
  Main lower bound of JT3 (V01/paper.md):
  For `0 < ell < 1`, `n : ℤ` with `0 < n`, and any admissible field `U` with `deg U = n`,
  `radInf ell n ≤ en ell U`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

private lemma poly_disk_dens2_cont (ell : ℝ) {P : ℂ → ℂ} {A1 A2 : ℂ → ℝ}
    (hP_cd : ContDiff ℝ ⊤ P)
    (hA1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A1)
    (hA2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A2) :
    Continuous (fun q : ℝ × ℝ => dens ell (P, A1, A2) ⟨q.1, q.2⟩) := by
  have htoC : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff
  have hP_c1 : ContDiff ℝ 1 P := hP_cd.of_le (by norm_num)
  have hA1_c1 : ContDiff ℝ 1 A1 := hA1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hA2_c1 : ContDiff ℝ 1 A2 := hA2.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdxP : Continuous (fun z : ℂ => deriv (fun t : ℝ => P (z + (t : ℂ))) 0) :=
    continuous_iff_continuousAt.mpr fun z => by
      have heq : (fun w : ℂ => deriv (fun t : ℝ => P (w + (t : ℂ))) 0) = fun w => fderiv ℝ P w 1 :=
        funext fun w => by
          simpa only [Function.comp_def, id_eq, add_zero, Complex.ofReal_zero, Complex.ofReal_one] using
            (((hP_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
              ((hasDerivAt_id 0).ofReal_comp.const_add w)).deriv
      rw [heq]; exact ((hP_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt
  have hdyP : Continuous (fun z : ℂ => deriv (fun t : ℝ => P (z + Complex.I * (t : ℂ))) 0) :=
    continuous_iff_continuousAt.mpr fun z => by
      have heq : (fun w : ℂ => deriv (fun t : ℝ => P (w + Complex.I * (t : ℂ))) 0) = fun w => fderiv ℝ P w Complex.I :=
        funext fun w => by
          simpa only [Function.comp_def, id_eq, add_zero, mul_zero, mul_one, Complex.ofReal_zero, Complex.ofReal_one] using
            (((hP_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
              (((hasDerivAt_id 0).ofReal_comp.const_mul Complex.I).const_add w)).deriv
      rw [heq]; exact ((hP_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt
  have hB_c : Continuous (magB (P, A1, A2)) := by
    have h1 : ∀ z : ℂ, dx A2 z = fderiv ℝ A2 z 1 := fun z => by
      simpa only [dx, Function.comp_def, id_eq, add_zero, Complex.ofReal_zero, Complex.ofReal_one] using
        (((hA2_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
          ((hasDerivAt_id 0).ofReal_comp.const_add z)).deriv
    have h2 : ∀ z : ℂ, dy A1 z = fderiv ℝ A1 z Complex.I := fun z => by
      simpa only [dy, Function.comp_def, id_eq, add_zero, mul_zero, mul_one, Complex.ofReal_zero, Complex.ofReal_one] using
        (((hA1_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
          (((hasDerivAt_id 0).ofReal_comp.const_mul Complex.I).const_add z)).deriv
    have heq : magB (P, A1, A2) = fun z : ℂ => fderiv ℝ A2 z 1 - fderiv ℝ A1 z Complex.I :=
      funext fun z => by change dx A2 z - dy A1 z = _; rw [h1 z, h2 z]
    rw [heq]
    exact ((hA2_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hA1_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hX_c : Continuous (covX (P, A1, A2)) :=
    hdxP.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hA1.continuous)).mul hP_cd.continuous)
  have hY_c : Continuous (covY (P, A1, A2)) :=
    hdyP.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hA2.continuous)).mul hP_cd.continuous)
  have hd_c : Continuous (dens ell (P, A1, A2)) := by
    unfold dens
    exact ((((hX_c.norm.pow 2).add (hY_c.norm.pow 2)).add (hB_c.pow 2)).add
      ((continuous_const.mul ((continuous_const.sub (hP_cd.continuous.norm.pow 2)).pow 2)).div_const 4)).div_const 2
  exact hd_c.comp htoC.continuous

private lemma poly_disk_ray_hit {g : ℝ × ℝ → ℝ} (hg_c : Continuous g) {R t₀ : ℝ}
    {pStar : ℝ × ℝ} (hpStar_mem : pStar ∈ ball2 R) (hpStar_zero : g pStar = 0)
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → t₀ ^ 2 < g p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ t₀ ^ 2) :
    (levelSet2 g R t).Nonempty := by
  let φ : ℝ → ℝ := fun τ => g ((1 - τ) • pStar + τ • (R, 0))
  have hφ_c : Continuous φ := hg_c.comp ((continuous_const.sub continuous_id).smul continuous_const |>.add (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [show (1 - (0 : ℝ)) • pStar + (0 : ℝ) • ((R : ℝ), (0 : ℝ)) = pStar by ext <;> simp]
    exact hpStar_zero
  have hφ1 : t₀ ^ 2 < φ 1 := by
    dsimp only [φ]
    rw [show (1 - (1 : ℝ)) • pStar + (1 : ℝ) • ((R : ℝ), (0 : ℝ)) = (R, 0) by ext <;> simp]
    exact hbd (R, 0) (by simp [closedBall2]) (by ring)
  obtain ⟨τ, hτ, hφτ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hφ_c.continuousOn
    (show t ∈ Ioo (φ 0) (φ 1) from ⟨by linarith only [ht0, hφ0], by linarith only [ht1, hφ1]⟩)
  refine ⟨(1 - τ) • pStar + τ • (R, 0), ?_, hφτ⟩
  simp only [ball2, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  have hdiff : ((1 - τ) * (pStar.1 ^ 2 + pStar.2 ^ 2) + τ * R ^ 2) -
      (((1 - τ) * pStar.1 + τ * R) ^ 2 + ((1 - τ) * pStar.2) ^ 2) =
      τ * (1 - τ) * ((pStar.1 - R) ^ 2 + pStar.2 ^ 2) := by ring
  have hc1 : ((1 - τ) * pStar.1 + τ * R) ^ 2 + ((1 - τ) * pStar.2) ^ 2 ≤
      (1 - τ) * (pStar.1 ^ 2 + pStar.2 ^ 2) + τ * R ^ 2 := by
    have hnn : 0 ≤ τ * (1 - τ) * ((pStar.1 - R) ^ 2 + pStar.2 ^ 2) :=
      mul_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) (by positivity)
    linarith only [hdiff, hnn]
  have hpm : pStar.1 ^ 2 + pStar.2 ^ 2 < R ^ 2 := hpStar_mem
  have hlt : (1 - τ) * (pStar.1 ^ 2 + pStar.2 ^ 2) < (1 - τ) * R ^ 2 :=
    mul_lt_mul_of_pos_left hpm (sub_pos.mpr hτ.2)
  linarith only [hc1, hlt]

private lemma poly_disk_pt_bd {ell : ℝ} {pRe pIm : Polynomial (Polynomial ℝ)} {A1 A2 : ℂ → ℝ}
    (hA1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A1)
    (hA2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A2) {p : ℝ × ℝ}
    (hgp : 0 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2)
    (hng : 0 < normGradG (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) p) :
    let u := poly2Eval pRe
    let v := poly2Eval pIm
    let g : ℝ × ℝ → ℝ := fun q => u q ^ 2 + v q ^ 2
    let P : ℂ → ℂ := fun z => ⟨u (z.re, z.im), v (z.re, z.im)⟩
    let a1 : ℝ × ℝ → ℝ := fun q => A1 ⟨q.1, q.2⟩
    let a2 : ℝ × ℝ → ℝ := fun q => A2 ⟨q.1, q.2⟩
    let Bfn : ℝ × ℝ → ℝ := fun q => gradGx a2 q - gradGy a1 q
    let ω1 : ℝ × ℝ → ℝ := fun q => (u q * gradGx v q - v q * gradGx u q) / g q
    let ω2 : ℝ × ℝ → ℝ := fun q => (u q * gradGy v q - v q * gradGy u q) / g q
    let vτ : ℝ × ℝ → ℝ := fun q => (ω1 q - a1 q) * (tangG g q).1 + (ω2 q - a2 q) * (tangG g q).2
    normGradG g p ^ 2 / (4 * g p) + g p * vτ p ^ 2 + Bfn p ^ 2 + ell * (1 - g p) ^ 2 / 4 ≤
      2 * dens ell (P, A1, A2) ⟨p.1, p.2⟩ := by
  intro u v g P a1 a2 Bfn ω1 ω2 vτ
  have htoC : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.of_le le_top
  have hcov := cov_sq_ge_normal_plus_tang (pRe := pRe) (pIm := pIm) (A1 := A1) (A2 := A2) hgp hng
  have hB_eq : magB (P, A1, A2) ⟨p.1, p.2⟩ = Bfn p := by
    unfold magB Bfn a1 a2 dx dy gradGx gradGy
    have hd1 : HasDerivAt (fun t : ℝ => A2 (⟨p.1, p.2⟩ + (t : ℂ))) (fderiv ℝ (fun q : ℝ × ℝ => A2 ⟨q.1, q.2⟩) p (1, 0)) 0 := by
      have hfp : HasFDerivAt (fun q : ℝ × ℝ => A2 ⟨q.1, q.2⟩) (fderiv ℝ (fun q : ℝ × ℝ => A2 ⟨q.1, q.2⟩) p) (p.1 + (0 : ℝ), p.2) := by
        rw [add_zero]; exact ((hA2.comp htoC).differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).differentiableAt.hasFDerivAt
      have hcomp := hfp.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2))
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t =>
        congr_arg A2 (Complex.ext (by simp) (by simp)))
    have hd2 : HasDerivAt (fun t : ℝ => A1 (⟨p.1, p.2⟩ + Complex.I * (t : ℂ))) (fderiv ℝ (fun q : ℝ × ℝ => A1 ⟨q.1, q.2⟩) p (0, 1)) 0 := by
      have hfp : HasFDerivAt (fun q : ℝ × ℝ => A1 ⟨q.1, q.2⟩) (fderiv ℝ (fun q : ℝ × ℝ => A1 ⟨q.1, q.2⟩) p) (p.1, p.2 + (0 : ℝ)) := by
        rw [add_zero]; exact ((hA1.comp htoC).differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).differentiableAt.hasFDerivAt
      have hcomp := hfp.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add p.2))
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t =>
        congr_arg A1 (Complex.ext (by simp) (by simp)))
    rw [hd1.deriv, hd2.deriv]
  have hdx_eq : deriv (fun t : ℝ => P (⟨p.1, p.2⟩ + (t : ℂ))) 0 = ⟨gradGx u p, gradGx v p⟩ := by
    have h1 := ((contDiff_poly2Eval pRe).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2))
    have h2 := ((contDiff_poly2Eval pIm).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2))
    have he : (fun t : ℝ => P (⟨p.1, p.2⟩ + (t : ℂ))) = fun t : ℝ => (u (p.1 + t, p.2) : ℂ) + (v (p.1 + t, p.2) : ℂ) * Complex.I :=
      funext fun t => Complex.ext (by simp [P, u]) (by simp [P, v])
    rw [he]; exact ((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv
      (Complex.ext (by dsimp only [gradGx, u]; simp) (by dsimp only [gradGx, v]; simp))).deriv
  have hdy_eq : deriv (fun t : ℝ => P (⟨p.1, p.2⟩ + Complex.I * (t : ℂ))) 0 = ⟨gradGy u p, gradGy v p⟩ := by
    have h1 := ((contDiff_poly2Eval pRe).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add p.2))
    have h2 := ((contDiff_poly2Eval pIm).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add p.2))
    have he : (fun t : ℝ => P (⟨p.1, p.2⟩ + Complex.I * (t : ℂ))) = fun t : ℝ => (u (p.1, p.2 + t) : ℂ) + (v (p.1, p.2 + t) : ℂ) * Complex.I :=
      funext fun t => Complex.ext (by simp [P, u]) (by simp [P, v])
    rw [he]; exact ((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv
      (Complex.ext (by dsimp only [gradGy, u]; simp) (by dsimp only [gradGy, v]; simp))).deriv
  have hns : ‖P ⟨p.1, p.2⟩‖ ^ 2 = g p := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [P, g, u, v]; ring
  dsimp only [dens, covX, covY]
  rw [hdx_eq, hdy_eq, hB_eq, hns]
  linarith only [hcov]

private lemma poly_disk_flux_diff {g : ℝ × ℝ → ℝ} (hg_c : Continuous g) {Bfn : ℝ × ℝ → ℝ}
    (hB_cont : Continuous Bfn) {R t₀ : ℝ} {Ureg : Set ℝ} (hUreg_open : IsOpen Ureg)
    (hbad_null : volume (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) = 0)
    (hcrit_null : volume {p : ℝ × ℝ | fderiv ℝ g p = 0} = 0)
    (hg_cd2 : ContDiff ℝ 2 g)
    {Bp_fn Bn_fn : ℝ → ℝ} (hBpint : Integrable Bp_fn volume) (hBnint : Integrable Bn_fn volume)
    (hBpeq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
      ∫ t in E, Bp_fn t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, ENNReal.ofReal (max (Bfn p) 0)).toReal)
    (hBneq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
      ∫ t in E, Bn_fn t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, ENNReal.ofReal (max (-Bfn p) 0)).toReal)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t₀ ^ 2) :
    (1 / (2 * Real.pi)) * (∫ p in sublevel2 g R b, Bfn p) -
      (1 / (2 * Real.pi)) * (∫ p in sublevel2 g R a, Bfn p) =
    (1 / (2 * Real.pi)) * ∫ t in Ioo a b ∩ Ureg, (Bp_fn t - Bn_fn t) := by
  have hsub_cl : ∀ s : ℝ, sublevel2 g R s ⊆ closedBall2 R :=
    fun _ (p : ℝ × ℝ) (hp : p ∈ sublevel2 g R _) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1
  have hball_cl : ball2 R ⊆ closedBall2 R :=
    fun (p : ℝ × ℝ) (hp : p ∈ ball2 R) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp
  have hdisj : Disjoint (sublevel2 g R a) (ball2 R ∩ g ⁻¹' Ico a b) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 => not_lt.mpr hp2.2.1 hp1.2
  have hunion : sublevel2 g R b = sublevel2 g R a ∪ (ball2 R ∩ g ⁻¹' Ico a b) := by
    ext p; constructor
    · rintro ⟨hpB, hpg⟩; by_cases h : g p < a
      · exact Or.inl ⟨hpB, h⟩
      · exact Or.inr ⟨hpB, not_lt.mp h, hpg⟩
    · rintro (⟨hpB, hpg⟩ | ⟨hpB, _, hpg⟩)
      · exact ⟨hpB, lt_of_lt_of_le hpg hab⟩
      · exact ⟨hpB, hpg⟩
  have hB_int_cl : IntegrableOn Bfn (closedBall2 R) :=
    hB_cont.continuousOn.integrableOn_compact (isCompact_closedBall2 R)
  have hdiff_s : (∫ p in sublevel2 g R b, Bfn p) - (∫ p in sublevel2 g R a, Bfn p) =
      ∫ p in ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg), Bfn p := by
    rw [hunion, setIntegral_union hdisj
      ((isOpen_ball2 R).measurableSet.inter (measurableSet_Ico.preimage hg_c.measurable))
      (hB_int_cl.mono_set (hsub_cl a)) (hB_int_cl.mono_set (inter_subset_left.trans hball_cl))]
    have hsymm : (ball2 R ∩ g ⁻¹' Ico a b : Set (ℝ × ℝ)) =ᵐ[volume] (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : (ball2 R ∩ g ⁻¹' Ico a b) \ (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) ⊆
            (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) ∪
            ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' {a}) ∪
            {p : ℝ × ℝ | fderiv ℝ g p = 0} := by
          rintro p ⟨⟨hpB, hpa, hpb⟩, hnot⟩
          by_cases hU : g p ∈ Ureg
          · rcases eq_or_lt_of_le hpa with heq | hlt
            · by_cases hf : fderiv ℝ g p = 0
              · exact Or.inr hf
              · exact Or.inl (Or.inr ⟨⟨hpB, hf⟩, heq.symm⟩)
            · exact absurd ⟨hpB, ⟨hlt, hpb⟩, hU⟩ hnot
          · exact Or.inl (Or.inl ⟨hpB, ⟨ha.trans hpa, hpb.le.trans hb⟩, hU⟩)
        exact measure_mono_null hsub (measure_union_null (measure_union_null hbad_null
          (volume_preimage_null_of_reg hg_cd2 (by simp))) hcrit_null)
      · rw [Set.sdiff_eq_empty.mpr (inter_subset_inter_right _ (preimage_mono (inter_subset_left.trans Ioo_subset_Ico_self))),
          measure_empty]
    rw [setIntegral_congr_set hsymm]; ring
  have hE_m : MeasurableSet (Ioo a b ∩ Ureg) := isOpen_Ioo.measurableSet.inter hUreg_open.measurableSet
  have hsubE : ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg) ⊆ closedBall2 R := inter_subset_left.trans hball_cl
  have hBp_intE : IntegrableOn (fun p => max (Bfn p) 0) (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) :=
    ((hB_cont.max continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall2 R)).mono_set hsubE
  have hBn_intE : IntegrableOn (fun p => max (-Bfn p) 0) (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) :=
    ((hB_cont.neg.max continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall2 R)).mono_set hsubE
  have hEm_pre : MeasurableSet (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) :=
    (isOpen_ball2 R).measurableSet.inter (hE_m.preimage hg_c.measurable)
  have hBp_s : ∫ t in Ioo a b ∩ Ureg, Bp_fn t = ∫ p in ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg), max (Bfn p) 0 := by
    rw [hBpeq hE_m inter_subset_right,
      ← ofReal_integral_eq_lintegral_ofReal hBp_intE (Eventually.of_forall fun _ => le_max_right _ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hEm_pre fun _ _ => le_max_right _ _)]
  have hBn_s : ∫ t in Ioo a b ∩ Ureg, Bn_fn t = ∫ p in ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg), max (-Bfn p) 0 := by
    rw [hBneq hE_m inter_subset_right,
      ← ofReal_integral_eq_lintegral_ofReal hBn_intE (Eventually.of_forall fun _ => le_max_right _ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hEm_pre fun _ _ => le_max_right _ _)]
  rw [← mul_sub, hdiff_s, integral_sub hBpint.integrableOn hBnint.integrableOn, hBp_s, hBn_s,
    ← integral_sub hBp_intE hBn_intE]
  congr 1; exact setIntegral_congr_fun hEm_pre fun p _ => by
    rcases le_total 0 (Bfn p) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
    · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring

private lemma poly_disk_energy_bd {ell R t₀ : ℝ} (hell : 0 < ell) (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1)
    {g : ℝ × ℝ → ℝ} (hg_c : Continuous g) {Bfn vτ dens2 : ℝ × ℝ → ℝ}
    (hB_cont : Continuous Bfn) (hdens2_nn : ∀ p, 0 ≤ dens2 p)
    (hdens2_int : IntegrableOn dens2 (ball2 R)) (hng_m : Measurable (normGradG g)) (hvτ_m : Measurable vτ)
    {Ureg : Set ℝ} (hUreg_open : IsOpen Ureg) (hUreg_sub : Ureg ⊆ Ioo 0 (t₀ ^ 2))
    {m' : ℝ → ℕ} {L' : ∀ c, Fin (m' c) → ℝ} {γ' : ∀ c, Fin (m' c) → ℝ → ℝ × ℝ}
    (hγ'_mem : ∀ c ∈ Ureg, ∀ k s, γ' c k s ∈ levelSet2 g R c)
    (hcoarea : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg → ∀ {H : ℝ × ℝ → ℝ≥0∞}, Measurable H →
      ∫⁻ p in ball2 R ∩ g ⁻¹' E, H p =
      ∫⁻ c in E, (∑ k : Fin (m' c), ∫⁻ s in Ico (0 : ℝ) (L' c k),
        H (γ' c k s) / ENNReal.ofReal (normGradG g (γ' c k s))))
    (hpt_bd : ∀ p ∈ ball2 R ∩ g ⁻¹' Ureg,
      normGradG g p ^ 2 / (4 * g p) + g p * vτ p ^ 2 + Bfn p ^ 2 + ell * (1 - g p) ^ 2 / 4 ≤ 2 * dens2 p)
    {I_fn Jdiv_fn tK_fn B2_fn : ℝ → ℝ}
    (hIm : Measurable I_fn) (hInn : ∀ t, 0 ≤ I_fn t) (hIint : Integrable I_fn volume)
    (hIae : ∀ᵐ t ∂volume.restrict Ureg, ENNReal.ofReal (I_fn t) =
      ∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), (1 : ℝ≥0∞) / ENNReal.ofReal (normGradG g (γ' t k s)))
    (hJdeq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
      ∫ t in E, Jdiv_fn t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, ENNReal.ofReal (normGradG g p ^ 2 / (4 * g p))).toReal)
    (hKeq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
      ∫ t in E, tK_fn t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, ENNReal.ofReal (g p * vτ p ^ 2)).toReal)
    (hB2eq : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
      ∫ t in E, B2_fn t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, ENNReal.ofReal (Bfn p ^ 2)).toReal)
    (hfin_Jdiv : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, ENNReal.ofReal (normGradG g p ^ 2 / (4 * g p)) < ⊤)
    (hfin_tK : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, ENNReal.ofReal (g p * vτ p ^ 2) < ⊤)
    (hfin_B2 : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, ENNReal.ofReal (Bfn p ^ 2) < ⊤) :
    (∫ t in Ureg, Jdiv_fn t) + (∫ t in Ureg, tK_fn t) + (∫ t in Ureg, B2_fn t) +
      (∫ t in Ureg, ell * (1 - t) ^ 2 / 4 * I_fn t) ≤ 2 * ∫ p in ball2 R, dens2 p := by
  let H_Jdiv : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (normGradG g q ^ 2 / (4 * g q))
  let H_tK : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (g q * vτ q ^ 2)
  let H_B2 : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Bfn q ^ 2)
  let H_W : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (ell * (1 - g q) ^ 2 / 4)
  have hm_Jdiv : Measurable H_Jdiv :=
    ENNReal.measurable_ofReal.comp ((hng_m.pow_const 2).div (measurable_const.mul hg_c.measurable))
  have hm_tK : Measurable H_tK :=
    ENNReal.measurable_ofReal.comp (hg_c.measurable.mul (hvτ_m.pow_const 2))
  have hm_B2 : Measurable H_B2 :=
    ENNReal.measurable_ofReal.comp (hB_cont.measurable.pow_const 2)
  have hm_W : Measurable H_W :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul ((measurable_const.sub hg_c.measurable).pow_const 2)).div_const 4)
  have hW_int : ∫ t in Ureg, ell * (1 - t) ^ 2 / 4 * I_fn t =
      (∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_W p).toReal := by
    have h1 := hcoarea hUreg_open.measurableSet Subset.rfl hm_W
    have h2 : ∫⁻ t in Ureg, ENNReal.ofReal (ell * (1 - t) ^ 2 / 4 * I_fn t) =
        ∫⁻ t in Ureg, (∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), H_W (γ' t k s) / ENNReal.ofReal (normGradG g (γ' t k s))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hUreg_open.measurableSet, hIae] with t ht hIe
      rw [ENNReal.ofReal_mul (by positivity), hIe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ico fun s _ => by
        dsimp [H_W]; rw [(hγ'_mem t ht k s).2, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ac_rfl
    have hW_nn : ∀ t, 0 ≤ ell * (1 - t) ^ 2 / 4 * I_fn t := fun t => mul_nonneg (by positivity) (hInn t)
    have hW_int_on : IntegrableOn (fun t => ell * (1 - t) ^ 2 / 4 * I_fn t) Ureg := by
      refine Integrable.mono' (hIint.integrableOn.const_mul (ell / 4))
        (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)).div_const 4).mul hIm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hUreg_open.measurableSet] with t ht
      have htb := hUreg_sub ht
      rw [Real.norm_of_nonneg (hW_nn t)]
      have ht1 : t < 1 := lt_trans htb.2 (by nlinarith only [ht₀, ht₀1])
      have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith only [htb.1, ht1]
      have hle : ell * (1 - t) ^ 2 / 4 ≤ ell / 4 := by
        have := mul_le_mul_of_nonneg_left h1t (div_nonneg hell.le (by norm_num : (0 : ℝ) ≤ 4))
        linarith only [this]
      exact mul_le_mul_of_nonneg_right hle (hInn t)
    rw [← ENNReal.toReal_ofReal (setIntegral_nonneg hUreg_open.measurableSet fun t _ => hW_nn t),
      ofReal_integral_eq_lintegral_ofReal hW_int_on (Eventually.of_forall hW_nn), h2, ← h1]
  have hsum_lint : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, (H_Jdiv p + H_tK p + H_B2 p + H_W p) ≤
      ∫⁻ p in ball2 R, ENNReal.ofReal (2 * dens2 p) := by
    calc ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, (H_Jdiv p + H_tK p + H_B2 p + H_W p)
        ≤ ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, ENNReal.ofReal (2 * dens2 p) := by
          refine lintegral_mono_ae ((ae_restrict_mem ((isOpen_ball2 R).measurableSet.inter (hUreg_open.measurableSet.preimage hg_c.measurable))).mono fun p hp => ?_)
          have hgp : 0 < g p := (hUreg_sub hp.2).1
          dsimp [H_Jdiv, H_tK, H_B2, H_W]
          rw [← ENNReal.ofReal_add (by positivity [hgp]) (by positivity [hgp]),
            ← ENNReal.ofReal_add (by positivity [hgp]) (by positivity),
            ← ENNReal.ofReal_add (by positivity [hgp]) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_bd p hp)
      _ ≤ ∫⁻ p in ball2 R, ENNReal.ofReal (2 * dens2 p) := lintegral_mono_set inter_subset_left
  have hadd1 := lintegral_add_left hm_Jdiv H_tK (μ := volume.restrict (ball2 R ∩ g ⁻¹' Ureg))
  have hadd2 := lintegral_add_left (hm_Jdiv.add hm_tK) H_B2 (μ := volume.restrict (ball2 R ∩ g ⁻¹' Ureg))
  have hadd3 := lintegral_add_left ((hm_Jdiv.add hm_tK).add hm_B2) H_W (μ := volume.restrict (ball2 R ∩ g ⁻¹' Ureg))
  simp only [Pi.add_apply] at hadd2 hadd3
  have hRHS_lt : ∫⁻ p in ball2 R, ENNReal.ofReal (2 * dens2 p) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hdens2_int.const_mul 2)
      (Eventually.of_forall fun p => show (0 : ℝ) ≤ 2 * dens2 p by linarith only [hdens2_nn p])]
    exact ENNReal.ofReal_lt_top
  have hfin_W : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_W p < ⊤ :=
    (lintegral_mono fun _ => le_add_self).trans_lt (hsum_lint.trans_lt hRHS_lt)
  rw [hJdeq hUreg_open.measurableSet Subset.rfl, hKeq hUreg_open.measurableSet Subset.rfl,
    hB2eq hUreg_open.measurableSet Subset.rfl, hW_int,
    ← ENNReal.toReal_add hfin_Jdiv.ne hfin_tK.ne,
    ← ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hfin_Jdiv, hfin_tK⟩).ne hfin_B2.ne,
    ← ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hfin_Jdiv, hfin_tK⟩, hfin_B2⟩).ne hfin_W.ne,
    ← hadd1, ← hadd2, ← hadd3]
  have hRHS_eq : 2 * ∫ p in ball2 R, dens2 p = (∫⁻ p in ball2 R, ENNReal.ofReal (2 * dens2 p)).toReal := by
    rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hdens2_int.const_mul 2)
      (Eventually.of_forall fun p => show (0 : ℝ) ≤ 2 * dens2 p by linarith only [hdens2_nn p]),
      ENNReal.toReal_ofReal (setIntegral_nonneg (isOpen_ball2 R).measurableSet fun p _ => by linarith only [hdens2_nn p])]
  rw [hRHS_eq]
  exact ENNReal.toReal_mono hRHS_lt.ne hsum_lint

lemma poly_disk_pushforward {ell : ℝ} (hell : 0 < ell) (hell1 : ell < 1)
    {n : ℤ} (hn : 0 < n) {pRe pIm : Polynomial (Polynomial ℝ)} {A1 A2 : ℂ → ℝ}
    (hA1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A1)
    (hA2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A2)
    {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1)
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 →
      t₀ ^ 2 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2)
    (hwind :
      let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
          deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
        2 * Real.pi * (n : ℝ)) :
    let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
    Nonempty (PolyDiskData ell n t₀ (∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z)) := by
  intro P
  let u := poly2Eval pRe
  let v := poly2Eval pIm
  let g : ℝ × ℝ → ℝ := fun q => u q ^ 2 + v q ^ 2
  let gPoly : Polynomial (Polynomial ℝ) := pRe ^ 2 + pIm ^ 2
  have hg_poly : ∀ q, poly2Eval gPoly q = g q := fun q => by
    simp [gPoly, g, u, v, poly2Eval, sq]
  have hg_cd3 : ContDiff ℝ 3 g :=
    (((contDiff_poly2Eval pRe).pow 2).add ((contDiff_poly2Eval pIm).pow 2)).of_le (by norm_num)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd3.of_le (by norm_num)
  have hP_cd : ContDiff ℝ ⊤ P := by
    have hP_eq : P = (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) ∘ fun z : ℂ => (poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)) :=
      funext fun z => Complex.ext rfl rfl
    rw [hP_eq]
    have hpr : ContDiff ℝ ⊤ (fun z : ℂ => (z.re, z.im)) := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp
      (((contDiff_poly2Eval pRe).comp hpr).prodMk ((contDiff_poly2Eval pIm).comp hpr))
  have htoC : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.of_le le_top
  let a1 : ℝ × ℝ → ℝ := fun q => A1 ⟨q.1, q.2⟩
  let a2 : ℝ × ℝ → ℝ := fun q => A2 ⟨q.1, q.2⟩
  let Bfn : ℝ × ℝ → ℝ := fun q => gradGx a2 q - gradGy a1 q
  have hB_cont : Continuous Bfn :=
    (contDiff_gradGx ((hA2.comp htoC).of_le (WithTop.coe_le_coe.mpr le_top))).continuous.sub
      (contDiff_gradGy ((hA1.comp htoC).of_le (WithTop.coe_le_coe.mpr le_top))).continuous
  -- Translate `∫_{ball R} dens ell (P, A1, A2)` to `ℝ × ℝ`
  let dens2 : ℝ × ℝ → ℝ := fun q => dens ell (P, A1, A2) ⟨q.1, q.2⟩
  have hdens2_cont : Continuous dens2 := poly_disk_dens2_cont ell hP_cd hA1 hA2
  have hdens_eq_r2 : ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z =
      ∫ p in ball2 R, dens2 p := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Metric.ball (0 : ℂ) R = Complex.measurableEquivRealProd ⁻¹' ball2 R := by
      ext z; simp only [Metric.mem_ball, dist_zero_right, mem_preimage, ball2]
      change ‖z‖ < R ↔ z.re ^ 2 + z.im ^ 2 < R ^ 2
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]; exact ⟨fun h => by nlinarith [norm_nonneg z], fun h => by nlinarith [norm_nonneg z]⟩
    rw [hpre]
    exact hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding dens2 (ball2 R)
  have hdens2_nn : ∀ p, 0 ≤ dens2 p := fun p => dens_nonneg hell.le (P, A1, A2) ⟨p.1, p.2⟩
  have hdens2_int : IntegrableOn dens2 (ball2 R) :=
    (hdens2_cont.continuousOn.integrableOn_compact (isCompact_closedBall2 R)).mono_set
      (fun p hp => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp)
  -- Steps 1-2: interior zero, null critical set and critical values
  obtain ⟨⟨pStar, hpStar_mem, hpStar_zero⟩, hcrit_null, hCritVal_closed, hCritVal_null, hbad_null⟩ :=
    poly_disk_has_zero_and_crit hn hR ht₀ hbd hwind
  let CritVal : Set ℝ := g '' {p ∈ closedBall2 R | fderiv ℝ g p = 0}
  let Ureg : Set ℝ := Ioo 0 (t₀ ^ 2) \ CritVal
  have hUreg_open : IsOpen Ureg := isOpen_Ioo.sdiff hCritVal_closed
  have hreg_U : ∀ c ∈ Ureg, ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0 := fun c hc p hp hfd =>
    hc.2 ⟨p, ⟨show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1, hfd⟩, hp.2⟩
  have hbd_U : ∀ c ∈ Ureg, ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p := fun c hc p hp hR' =>
    lt_trans hc.1.2 (hbd p hp hR')
  -- Step 3: Level-set decomposition on `Ureg`
  choose m L γ hL hγ_cd hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov using
    fun c : Ureg => exists_levelSet_curves hg_cd2 (hbd_U c.1 c.2) (hreg_U c.1 c.2)
  let m' : ℝ → ℕ := fun c => if h : c ∈ Ureg then m ⟨c, h⟩ else 0
  let L' : ∀ c, Fin (m' c) → ℝ := fun c k =>
    if h : c ∈ Ureg then L ⟨c, h⟩ (k.cast (by simp [m', h])) else 1
  let γ' : ∀ c, Fin (m' c) → ℝ → ℝ × ℝ := fun c k =>
    if h : c ∈ Ureg then γ ⟨c, h⟩ (k.cast (by simp [m', h])) else fun _ => (0, 0)
  have hγ'_mem : ∀ c ∈ Ureg, ∀ k s, γ' c k s ∈ levelSet2 g R c := fun c hc k s => by
    simp [γ', hc]; exact hγ_mem ⟨c, hc⟩ _ s
  have hγ'_per : ∀ c ∈ Ureg, ∀ k s, γ' c k (s + L' c k) = γ' c k s := fun c hc k s => by
    simp [γ', L', hc]; exact hγ_per ⟨c, hc⟩ _ s
  have hγ'_der : ∀ c ∈ Ureg, ∀ k s, HasDerivAt (γ' c k) (tangG g (γ' c k s)) s := fun c hc k s => by
    simp [γ', hc]; exact hγ_der ⟨c, hc⟩ _ s
  have hγ'_inj : ∀ c ∈ Ureg, ∀ k s₁ s₂, s₁ ∈ Ico 0 (L' c k) → s₂ ∈ Ico 0 (L' c k) → γ' c k s₁ = γ' c k s₂ → s₁ = s₂ :=
    fun c hc k s₁ s₂ h1 h2 he => by
      simp [L', hc] at h1 h2; simp [γ', hc] at he; exact hγ_inj ⟨c, hc⟩ _ s₁ s₂ h1 h2 he
  have hγ'_disj : ∀ c ∈ Ureg, ∀ k₁ k₂ s₁ s₂, γ' c k₁ s₁ = γ' c k₂ s₂ → k₁ = k₂ :=
    fun c hc k₁ k₂ s₁ s₂ he => by
      simp [γ', hc] at he
      exact Fin.ext (by simpa using congr_arg Fin.val (hγ_disj ⟨c, hc⟩ _ _ s₁ s₂ he))
  have hγ'_cov : ∀ c ∈ Ureg, (⋃ k : Fin (m' c), γ' c k '' Ico 0 (L' c k)) = levelSet2 g R c := fun c hc => by
    rw [← hγ_cov ⟨c, hc⟩]; ext p; simp only [mem_iUnion, mem_image, γ', L', hc, dite_true]
    exact ⟨fun ⟨k, s, hs, he⟩ => ⟨k.cast (by simp [m', hc]), s, hs, he⟩,
           fun ⟨k, s, hs, he⟩ => ⟨k.cast (by simp [m', hc]), s, hs, he⟩⟩
  have hcoarea : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg → ∀ {H : ℝ × ℝ → ℝ≥0∞}, Measurable H →
      ∫⁻ p in ball2 R ∩ g ⁻¹' E, H p =
      ∫⁻ c in E, (∑ k : Fin (m' c), ∫⁻ s in Ico (0 : ℝ) (L' c k),
        H (γ' c k s) / ENNReal.ofReal (normGradG g (γ' c k s))) := fun {_} hEm hEs {_} hHm =>
    coarea_levelSet hg_cd2 hUreg_open hreg_U m' L' γ' hγ'_mem hγ'_per hγ'_der hγ'_inj hγ'_disj hγ'_cov hEm hEs hHm
  -- Step 4: Sublevel area `s(t)` and flux `flux(t)`
  let sArea : ℝ → ℝ := fun t => (volume (sublevel2 g R t)).toReal
  let flux : ℝ → ℝ := fun t => (1 / (2 * Real.pi)) * ∫ p in sublevel2 g R t, Bfn p
  have hS_fin : ∀ t, volume (sublevel2 g R t) < ⊤ := fun t =>
    (measure_mono (fun p (hp : p ∈ sublevel2 g R t) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1)).trans_lt
      (isCompact_closedBall2 R).measure_lt_top
  have hS_vol_eq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
      sArea b - sArea a = (volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg))).toReal := by
    intro a b ha hab hb
    have hdisj : Disjoint (sublevel2 g R a) (ball2 R ∩ g ⁻¹' Ico a b) :=
      Set.disjoint_left.mpr fun p hp1 hp2 => not_lt.mpr hp2.2.1 hp1.2
    have hunion : sublevel2 g R b = sublevel2 g R a ∪ (ball2 R ∩ g ⁻¹' Ico a b) := by
      ext p; constructor
      · rintro ⟨hpB, hpg⟩; by_cases h : g p < a
        · exact Or.inl ⟨hpB, h⟩
        · exact Or.inr ⟨hpB, not_lt.mp h, hpg⟩
      · rintro (⟨hpB, hpg⟩ | ⟨hpB, _, hpg⟩)
        · exact ⟨hpB, lt_of_lt_of_le hpg hab⟩
        · exact ⟨hpB, hpg⟩
    have hm_diff : MeasurableSet (ball2 R ∩ g ⁻¹' Ico a b) :=
      (isOpen_ball2 R).measurableSet.inter (measurableSet_Ico.preimage hg_cd2.continuous.measurable)
    have hnull_eq : volume (ball2 R ∩ g ⁻¹' Ico a b) = volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) := by
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ (preimage_mono (inter_subset_left.trans Ioo_subset_Ico_self))))
      have hsub : ball2 R ∩ g ⁻¹' Ico a b ⊆
          (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) ∪
          (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) ∪
          ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' {a}) ∪
          {p : ℝ × ℝ | fderiv ℝ g p = 0} := by
        rintro p ⟨hpB, hpa, hpb⟩
        by_cases hU : g p ∈ Ureg
        · rcases eq_or_lt_of_le hpa with heq | hlt
          · by_cases hf : fderiv ℝ g p = 0
            · exact Or.inr hf
            · exact Or.inl (Or.inr ⟨⟨hpB, hf⟩, heq.symm⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hpB, ⟨hlt, hpb⟩, hU⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hpB, ⟨ha.trans hpa, hpb.le.trans hb⟩, hU⟩))
      have ha0 : volume ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' {a}) = 0 :=
        volume_preimage_null_of_reg hg_cd2 (by simp)
      calc volume (ball2 R ∩ g ⁻¹' Ico a b)
          ≤ volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) + volume (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) +
            volume ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' {a}) + volume {p : ℝ × ℝ | fderiv ℝ g p = 0} :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
        _ = volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) := by rw [hbad_null, ha0, hcrit_null]; simp
    have hvol := measure_union (μ := volume) hdisj hm_diff
    rw [← hunion, hnull_eq] at hvol
    have hfin_a := hS_fin a
    have hfin_d : volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) < ⊤ :=
      (measure_mono (fun (p : ℝ × ℝ) (hp : p ∈ ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) =>
        show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1)).trans_lt (isCompact_closedBall2 R).measure_lt_top
    rw [show sArea b = (volume (sublevel2 g R b)).toReal from rfl, hvol,
      ENNReal.toReal_add hfin_a.ne hfin_d.ne]; ring
  -- `sArea` is strictly increasing on `[0, t₀^2]` and `sArea 0 = 0`
  have hs0 : sArea 0 = 0 := by
    dsimp [sArea]
    have he : sublevel2 g R 0 = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
      not_lt.mpr (by dsimp [g]; positivity) hp.2
    rw [he, measure_empty, ENNReal.toReal_zero]
  have hS_strict : StrictMonoOn sArea (Icc 0 (t₀ ^ 2)) := by
    intro a ha b hb hab
    have hray : ∃ p : ℝ × ℝ, p ∈ ball2 R ∧ a < g p ∧ g p < b := by
      obtain ⟨p, hpB, hpg⟩ := poly_disk_ray_hit hg_cd2.continuous hpStar_mem hpStar_zero hbd
        (t := (a + b) / 2) (by linarith only [ha.1, hab]) (by linarith only [hb.2, hab])
      exact ⟨p, hpB, by linarith only [hab, hpg], by linarith only [hab, hpg]⟩
    obtain ⟨p, hpB, hpa, hpb⟩ := hray
    have hopen : IsOpen (ball2 R ∩ g ⁻¹' Ioo a b) :=
      (isOpen_ball2 R).inter (isOpen_Ioo.preimage hg_cd2.continuous)
    have hpos : 0 < volume (ball2 R ∩ g ⁻¹' Ioo a b) := hopen.measure_pos volume ⟨p, hpB, hpa, hpb⟩
    have hfin : volume (ball2 R ∩ g ⁻¹' Ioo a b) < ⊤ :=
      (measure_mono (fun (q : ℝ × ℝ) (hq : q ∈ ball2 R ∩ g ⁻¹' Ioo a b) =>
        show q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 from le_of_lt hq.1)).trans_lt (isCompact_closedBall2 R).measure_lt_top
    have hpos_r : 0 < (volume (ball2 R ∩ g ⁻¹' Ioo a b)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hsub_le : volume (ball2 R ∩ g ⁻¹' Ioo a b) = volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) := by
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_left)))
      have hsub : ball2 R ∩ g ⁻¹' Ioo a b ⊆
          (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) ∪ (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) := fun q ⟨hqB, hqa, hqb⟩ => by
        by_cases hU : g q ∈ Ureg
        · exact Or.inl ⟨hqB, ⟨hqa, hqb⟩, hU⟩
        · exact Or.inr ⟨hqB, ⟨ha.1.trans hqa.le, hqb.le.trans hb.2⟩, hU⟩
      calc volume (ball2 R ∩ g ⁻¹' Ioo a b)
          ≤ volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) + volume (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = volume (ball2 R ∩ g ⁻¹' (Ioo a b ∩ Ureg)) := by rw [hbad_null, add_zero]
    have hdiff := hS_vol_eq ha.1 hab.le hb.2
    rw [← hsub_le] at hdiff; linarith
  -- Define measurable densities `I_fn, J_fn, Jdiv_fn, tK_fn, B2_fn, Bp_fn, Bn_fn` via `coarea_levelSet_fn`
  let μ0 : Measure ℝ := volume.restrict Ureg
  have hcoarea_rn : ∀ (H : ℝ × ℝ → ℝ≥0∞), Measurable H →
      ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H p < ⊤ →
      ∃ F : ℝ → ℝ, Measurable F ∧ (∀ t, 0 ≤ F t) ∧ (∀ t, t ∉ Ureg → F t = 0) ∧
        Integrable F ∧
        (∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Ureg →
          ∫ t in E, F t = (∫⁻ p in ball2 R ∩ g ⁻¹' E, H p).toReal) ∧
        (∀ᵐ t ∂μ0, ENNReal.ofReal (F t) = ∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k),
          H (γ' t k s) / ENNReal.ofReal (normGradG g (γ' t k s))) := by
    intro H hHm hHfin
    obtain ⟨Fe, hFe_m, hFe_val, hFe_int⟩ := coarea_levelSet_fn hg_cd2 hUreg_open hreg_U m' L' γ'
      hγ'_mem hγ'_per hγ'_der hγ'_inj hγ'_disj hγ'_cov hUreg_open.measurableSet Subset.rfl hHm
    have hFe_lt : ∀ᵐ t ∂μ0, Fe t < ⊤ :=
      ae_lt_top hFe_m (by change ∫⁻ t in Ureg, Fe t ≠ ⊤; rw [← hFe_int]; exact hHfin.ne)
    let F : ℝ → ℝ := Ureg.indicator (fun t => (Fe t).toReal)
    have hF_m : Measurable F := hFe_m.ennreal_toReal.indicator hUreg_open.measurableSet
    have hF_int : Integrable F := by
      refine (integrable_indicator_iff hUreg_open.measurableSet).mpr ?_
      exact integrable_toReal_of_lintegral_ne_top hFe_m.aemeasurable
        (by change ∫⁻ t in Ureg, Fe t ≠ ⊤; rw [← hFe_int]; exact hHfin.ne)
    refine ⟨F, hF_m, fun t => by by_cases h : t ∈ Ureg <;> simp [F, h],
      fun t ht => Set.indicator_of_notMem ht _, hF_int, ?_, ?_⟩
    · intro E hEm hEs
      have h1 : ∫ t in E, F t = ∫ t in E, (Fe t).toReal :=
        setIntegral_congr_fun hEm fun t ht => Set.indicator_of_mem (hEs ht) _
      rw [h1, integral_toReal hFe_m.aemeasurable (ae_restrict_of_ae_restrict_of_subset hEs hFe_lt)]
      congr 1; rw [hcoarea hEm hEs hHm]
      exact setLIntegral_congr_fun hEm fun c hc => hFe_val c (hEs hc)
    · filter_upwards [hFe_lt, ae_restrict_mem hUreg_open.measurableSet] with t hlt ht
      rw [show F t = (Fe t).toReal from Set.indicator_of_mem ht _, ENNReal.ofReal_toReal hlt.ne, hFe_val t ht]
  -- Extract `I_fn, J_fn, Jdiv_fn, tK_fn, B2_fn, Bp_fn, Bn_fn`!
  let ω1 : ℝ × ℝ → ℝ := fun q => (u q * gradGx v q - v q * gradGx u q) / g q
  let ω2 : ℝ × ℝ → ℝ := fun q => (u q * gradGy v q - v q * gradGy u q) / g q
  let vτ : ℝ × ℝ → ℝ := fun q => (ω1 q - a1 q) * (tangG g q).1 + (ω2 q - a2 q) * (tangG g q).2
  have hω1_m : Measurable ω1 :=
    ((((contDiff_poly2Eval pRe).continuous.mul (contDiff_gradGx ((contDiff_poly2Eval pIm).of_le (by norm_num))).continuous).sub
      ((contDiff_poly2Eval pIm).continuous.mul (contDiff_gradGx ((contDiff_poly2Eval pRe).of_le (by norm_num))).continuous)).measurable.div
        hg_cd2.continuous.measurable)
  have hω2_m : Measurable ω2 :=
    ((((contDiff_poly2Eval pRe).continuous.mul (contDiff_gradGy ((contDiff_poly2Eval pIm).of_le (by norm_num))).continuous).sub
      ((contDiff_poly2Eval pIm).continuous.mul (contDiff_gradGy ((contDiff_poly2Eval pRe).of_le (by norm_num))).continuous)).measurable.div
        hg_cd2.continuous.measurable)
  have hng_m : Measurable (normGradG g) :=
    (((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2)).sqrt.measurable
  have htang_m : Measurable (tangG g) :=
    ((contDiff_gradGy hg_cd2).continuous.neg.measurable.div hng_m).prodMk
      ((contDiff_gradGx hg_cd2).continuous.measurable.div hng_m)
  have hvτ_m : Measurable vτ :=
    ((hω1_m.sub (hA1.continuous.comp htoC.continuous).measurable).mul htang_m.fst).add
      ((hω2_m.sub (hA2.continuous.comp htoC.continuous).measurable).mul htang_m.snd)
  let H_I : ℝ × ℝ → ℝ≥0∞ := fun _ => 1
  let H_J : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (normGradG g q ^ 2)
  let H_Jdiv : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (normGradG g q ^ 2 / (4 * g q))
  let H_tK : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (g q * vτ q ^ 2)
  let H_B2 : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Bfn q ^ 2)
  let H_Bp : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (max (Bfn q) 0)
  let H_Bn : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (max (-Bfn q) 0)
  have hfin_ball : volume (ball2 R ∩ g ⁻¹' Ureg) < ⊤ :=
    (measure_mono (fun p (hp : p ∈ ball2 R ∩ g ⁻¹' Ureg) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1)).trans_lt (isCompact_closedBall2 R).measure_lt_top
  have hfin_I : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_I p < ⊤ := by
    simpa [H_I] using hfin_ball
  have hfin_dens : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, ENNReal.ofReal (2 * dens2 p) < ⊤ := by
    have h1 : IntegrableOn (fun p => 2 * dens2 p) (ball2 R ∩ g ⁻¹' Ureg) :=
      IntegrableOn.mono_set (hdens2_int.const_mul 2) inter_subset_left
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun p => show (0 : ℝ) ≤ 2 * dens2 p by linarith only [hdens2_nn p])]
    exact ENNReal.ofReal_lt_top
  have hpt_bd : ∀ p ∈ ball2 R ∩ g ⁻¹' Ureg,
      normGradG g p ^ 2 / (4 * g p) + g p * vτ p ^ 2 + Bfn p ^ 2 + ell * (1 - g p) ^ 2 / 4 ≤ 2 * dens2 p :=
    fun p hp => poly_disk_pt_bd hA1 hA2 hp.2.1.1 (normGradG_pos_of_fderiv_ne_zero (hreg_U (g p) hp.2 p ⟨hp.1, rfl⟩))
  have hfin_J : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_J p < ⊤ := by
    have h1 : IntegrableOn (fun p => normGradG g p ^ 2) (ball2 R) :=
      ((((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall2 R)).mono_set (fun (p : ℝ × ℝ) (hp : p ∈ ball2 R) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp)
        |>.congr_fun (fun p _ => (normGradG_sq g p).symm) (isOpen_ball2 R).measurableSet
    have h2 : IntegrableOn (fun p => normGradG g p ^ 2) (ball2 R ∩ g ⁻¹' Ureg) :=
      IntegrableOn.mono_set h1 inter_subset_left
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hfin_Jdiv : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_Jdiv p < ⊤ :=
    (setLIntegral_mono (hdens2_cont.const_mul 2).measurable.ennreal_ofReal
      fun p hp => ENNReal.ofReal_le_ofReal (by
        have hp' := hpt_bd p hp
        linarith only [hp', show 0 ≤ g p * vτ p ^ 2 by have := hp.2.1.1; positivity,
          show 0 ≤ Bfn p ^ 2 by positivity, show 0 ≤ ell * (1 - g p) ^ 2 / 4 by positivity])).trans_lt hfin_dens
  have hfin_tK : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_tK p < ⊤ :=
    (setLIntegral_mono (hdens2_cont.const_mul 2).measurable.ennreal_ofReal
      fun p hp => ENNReal.ofReal_le_ofReal (by
        have hp' := hpt_bd p hp
        linarith only [hp', show 0 ≤ normGradG g p ^ 2 / (4 * g p) by have := hp.2.1.1; positivity,
          show 0 ≤ Bfn p ^ 2 by positivity, show 0 ≤ ell * (1 - g p) ^ 2 / 4 by positivity])).trans_lt hfin_dens
  obtain ⟨MB, hMB⟩ := (isCompact_closedBall2 R).exists_bound_of_continuousOn hB_cont.continuousOn
  let MB' : ℝ := max MB 0
  have hB_bd : ∀ p ∈ closedBall2 R, |Bfn p| ≤ MB' := fun p hp => by
    have := (hMB p hp).trans (le_max_left MB 0); rwa [Real.norm_eq_abs] at this
  have hfin_B2 : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_B2 p < ⊤ :=
    (setLIntegral_mono (g := fun _ => ENNReal.ofReal (MB' ^ 2)) measurable_const
      fun p hp => ENNReal.ofReal_le_ofReal (by
        have h := hB_bd p (show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1)
        have hmb_nn : 0 ≤ MB' := le_max_right MB 0
        rw [← sq_abs (Bfn p)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)).trans_lt
      (by simp only [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_ball)
  have hfin_Bp : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_Bp p < ⊤ :=
    (setLIntegral_mono (g := fun _ => ENNReal.ofReal MB') measurable_const
      fun (p : ℝ × ℝ) (hp : p ∈ ball2 R ∩ g ⁻¹' Ureg) => ENNReal.ofReal_le_ofReal (max_le ((le_abs_self _).trans
        (hB_bd p (show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1))) (le_max_right MB 0))).trans_lt
      (by simp only [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_ball)
  have hfin_Bn : ∫⁻ p in ball2 R ∩ g ⁻¹' Ureg, H_Bn p < ⊤ :=
    (setLIntegral_mono (g := fun _ => ENNReal.ofReal MB') measurable_const
      fun (p : ℝ × ℝ) (hp : p ∈ ball2 R ∩ g ⁻¹' Ureg) => ENNReal.ofReal_le_ofReal (max_le ((neg_le_abs _).trans
        (hB_bd p (show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1))) (le_max_right MB 0))).trans_lt
      (by simp only [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_ball)
  obtain ⟨I_fn, hIm, hInn, hIout, hIint, hIeq, hIae⟩ := hcoarea_rn H_I measurable_const hfin_I
  obtain ⟨J_fn, hJm, hJnn, hJout, hJint, hJeq, hJae⟩ := hcoarea_rn H_J (ENNReal.measurable_ofReal.comp (hng_m.pow_const 2)) hfin_J
  obtain ⟨Jdiv_fn, hJdm, hJdnn, hJdout, hJdint, hJdeq, hJdae⟩ :=
    hcoarea_rn H_Jdiv (ENNReal.measurable_ofReal.comp ((hng_m.pow_const 2).div (measurable_const.mul hg_cd2.continuous.measurable))) hfin_Jdiv
  obtain ⟨tK_fn, hKm, hKnn, hKout, hKint, hKeq, hKae⟩ :=
    hcoarea_rn H_tK (ENNReal.measurable_ofReal.comp (hg_cd2.continuous.measurable.mul (hvτ_m.pow_const 2))) hfin_tK
  obtain ⟨B2_fn, hB2m, hB2nn, hB2out, hB2int, hB2eq, hB2ae⟩ :=
    hcoarea_rn H_B2 (ENNReal.measurable_ofReal.comp (hB_cont.measurable.pow_const 2)) hfin_B2
  obtain ⟨Bp_fn, hBpm, hBpnn, hBpout, hBpint, hBpeq, hBpae⟩ :=
    hcoarea_rn H_Bp (ENNReal.measurable_ofReal.comp (hB_cont.measurable.max measurable_const)) hfin_Bp
  obtain ⟨Bn_fn, hBnm, hBnnn, hBnout, hBnint, hBneq, hBnae⟩ :=
    hcoarea_rn H_Bn (ENNReal.measurable_ofReal.comp (hB_cont.measurable.neg.max measurable_const)) hfin_Bn
  -- `sArea` integral representation & continuity on `[0, t₀^2]`
  have hS_int_I : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
      sArea b - sArea a = ∫ t in Ioo a b ∩ Ureg, I_fn t := by
    intro a b ha hab hb
    rw [hS_vol_eq ha hab hb, hIeq (isOpen_Ioo.measurableSet.inter hUreg_open.measurableSet) inter_subset_right]
    simp [H_I]
  obtain ⟨R₀, T, hR₀_pos, hT_cont, hT_mem, hT_strict, hT_0, hT_top, hS_T, hpush_lint⟩ :=
    poly_disk_pushforward_map ht₀ hUreg_open hIm hInn hIout hIint hs0 hS_strict hS_int_I
  have hUreg_ne : ∀ t ∈ Ureg, (levelSet2 g R t).Nonempty := fun t ht =>
    poly_disk_ray_hit hg_cd2.continuous hpStar_mem hpStar_zero hbd ht.1.1 ht.1.2.le
  have hI_pos_ae : ∀ᵐ t ∂μ0, 0 < I_fn t := by
    filter_upwards [ae_restrict_mem hUreg_open.measurableSet, hIae] with t ht hIe
    obtain ⟨q₀, hq₀⟩ := hUreg_ne t ht
    have hcov_q := hγ'_cov t ht
    rw [← hcov_q] at hq₀
    simp only [Set.mem_iUnion, Set.mem_image] at hq₀
    obtain ⟨k₀, s₀, hs₀, _⟩ := hq₀
    have hLk_pos : 0 < L' t k₀ := by simp [L', ht]; exact hL ⟨t, ht⟩ _
    have hng_c : Continuous (fun s => normGradG g (γ' t k₀ s)) :=
      (((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2)).sqrt.comp
        (continuous_iff_continuousAt.mpr fun s => (hγ'_der t ht k₀ s).continuousAt)
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hng_c.continuousOn (s := Icc 0 (L' t k₀)))
    let Mg' : ℝ := max Mg 1
    have hMg'_pos : 0 < Mg' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hlo : ENNReal.ofReal (L' t k₀ / Mg') ≤ ENNReal.ofReal (I_fn t) := by
      rw [hIe]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k₀))
      calc ENNReal.ofReal (L' t k₀ / Mg')
          = ∫⁻ _ in Ico (0 : ℝ) (L' t k₀), (1 : ℝ≥0∞) / ENNReal.ofReal Mg' := by
            rw [setLIntegral_const, Real.volume_Ico, sub_zero, one_div, ← ENNReal.ofReal_inv_of_pos hMg'_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hMg'_pos.le)]; congr 1; ring
        _ ≤ ∫⁻ s in Ico (0 : ℝ) (L' t k₀), H_I (γ' t k₀ s) / ENNReal.ofReal (normGradG g (γ' t k₀ s)) := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun s hs => ?_)
            dsimp [H_I]; refine ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal ?_) _
            exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact (hMg s (Ico_subset_Icc_self hs)).trans (le_max_left Mg 1))
    exact lt_of_lt_of_le (div_pos hLk_pos hMg'_pos) ((ENNReal.ofReal_le_ofReal_iff (hInn t)).mp hlo)
  have hlevel_ae : ∀ᵐ t ∂μ0,
      0 < I_fn t ∧
      4 * Real.pi * sArea t ≤ J_fn t * I_fn t ∧
      Jdiv_fn t = J_fn t / (4 * t) ∧
      (Bp_fn t - Bn_fn t) ^ 2 ≤ B2_fn t * I_fn t ∧
      (2 * Real.pi * |((n : ℝ) - flux t)|) ^ 2 ≤ J_fn t * tK_fn t / t := by
    filter_upwards [ae_restrict_mem hUreg_open.measurableSet, hI_pos_ae, hIae, hJae, hJdae, hKae, hB2ae, hBpae, hBnae]
      with t ht hIpos hIe hJe hJde hKe hB2e hBpe hBne
    have ht_pos : 0 < t := ht.1.1
    have hL_t : ∀ k : Fin (m' t), 0 < L' t k := fun k => by simp [L', ht]; exact hL ⟨t, ht⟩ _
    have hcd_t : ∀ k : Fin (m' t), ContDiff ℝ 2 (γ' t k) := fun k => by simp [γ', ht]; exact hγ_cd ⟨t, ht⟩ _
    have hng_cont : ∀ k : Fin (m' t), Continuous (fun s => normGradG g (γ' t k s)) := fun k =>
      (((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2)).sqrt.comp (hcd_t k).continuous
    have hng_pos : ∀ k : Fin (m' t), ∀ s : ℝ, 0 < normGradG g (γ' t k s) := fun k s =>
      normGradG_pos_of_fderiv_ne_zero (hreg_U t ht (γ' t k s) (hγ'_mem t ht k s))
    have hvτ_c : ∀ k : Fin (m' t), Continuous (fun s => vτ (γ' t k s)) := fun k => by
      have hpos_k : ∀ s, 0 < g (γ' t k s) := fun s => by rw [(hγ'_mem t ht k s).2]; exact ht_pos
      have hω1_c : Continuous (fun s => ω1 (γ' t k s)) :=
        ((((contDiff_poly2Eval pRe).continuous.comp (hcd_t k).continuous).mul
          ((contDiff_gradGx ((contDiff_poly2Eval pIm).of_le (by norm_num))).continuous.comp (hcd_t k).continuous)).sub
         (((contDiff_poly2Eval pIm).continuous.comp (hcd_t k).continuous).mul
          ((contDiff_gradGx ((contDiff_poly2Eval pRe).of_le (by norm_num))).continuous.comp (hcd_t k).continuous))).div
          (hg_cd2.continuous.comp (hcd_t k).continuous) fun s => (hpos_k s).ne'
      have hω2_c : Continuous (fun s => ω2 (γ' t k s)) :=
        ((((contDiff_poly2Eval pRe).continuous.comp (hcd_t k).continuous).mul
          ((contDiff_gradGy ((contDiff_poly2Eval pIm).of_le (by norm_num))).continuous.comp (hcd_t k).continuous)).sub
         (((contDiff_poly2Eval pIm).continuous.comp (hcd_t k).continuous).mul
          ((contDiff_gradGy ((contDiff_poly2Eval pRe).of_le (by norm_num))).continuous.comp (hcd_t k).continuous))).div
          (hg_cd2.continuous.comp (hcd_t k).continuous) fun s => (hpos_k s).ne'
      have ht1_c : Continuous (fun s => (tangG g (γ' t k s)).1) :=
        ((contDiff_gradGy hg_cd2).continuous.neg.comp (hcd_t k).continuous).div (hng_cont k) fun s => (hng_pos k s).ne'
      have ht2_c : Continuous (fun s => (tangG g (γ' t k s)).2) :=
        ((contDiff_gradGx hg_cd2).continuous.comp (hcd_t k).continuous).div (hng_cont k) fun s => (hng_pos k s).ne'
      exact ((hω1_c.sub ((hA1.continuous.comp htoC.continuous).comp (hcd_t k).continuous)).mul ht1_c).add
        ((hω2_c.sub ((hA2.continuous.comp htoC.continuous).comp (hcd_t k).continuous)).mul ht2_c)
    have hto_int : ∀ (k : Fin (m' t)) (φ : ℝ → ℝ), Continuous φ → (∀ s, 0 ≤ φ s) →
        (∫⁻ s in Ico (0 : ℝ) (L' t k), ENNReal.ofReal (φ s)).toReal = ∫ s in Ico (0 : ℝ) (L' t k), φ s := fun k φ hφc hφnn => by
      have hi : IntegrableOn φ (Ico 0 (L' t k)) := hφc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ico fun s _ => hφnn s),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun s _ => hφnn s)]
    have hto_sum : ∀ (ψ : ℝ × ℝ → ℝ), Continuous ψ → (∀ q ∈ levelSet2 g R t, 0 ≤ ψ q) →
        (∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), ENNReal.ofReal (ψ (γ' t k s)) / ENNReal.ofReal (normGradG g (γ' t k s))).toReal =
        ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), ψ (γ' t k s) / normGradG g (γ' t k s) := fun ψ hψc hψnn => by
      have hterm : ∀ k : Fin (m' t),
          ∫⁻ s in Ico (0 : ℝ) (L' t k), ENNReal.ofReal (ψ (γ' t k s)) / ENNReal.ofReal (normGradG g (γ' t k s)) =
          ENNReal.ofReal (∫ s in Ico (0 : ℝ) (L' t k), ψ (γ' t k s) / normGradG g (γ' t k s)) := fun k => by
        have hc : Continuous (fun s => ψ (γ' t k s) / normGradG g (γ' t k s)) :=
          (hψc.comp (hcd_t k).continuous).div (hng_cont k) fun s => (hng_pos k s).ne'
        have hi : IntegrableOn (fun s => ψ (γ' t k s) / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
          hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        rw [ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ico fun s _ =>
          div_nonneg (hψnn _ (hγ'_mem t ht k s)) (hng_pos k s).le)]
        refine setLIntegral_congr_fun measurableSet_Ico fun s _ =>
          (ENNReal.ofReal_div_of_pos (hng_pos k s)).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => setIntegral_nonneg measurableSet_Ico fun s _ =>
        div_nonneg (hψnn _ (hγ'_mem t ht k s)) (hng_pos k s).le,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => setIntegral_nonneg measurableSet_Ico fun s _ =>
          div_nonneg (hψnn _ (hγ'_mem t ht k s)) (hng_pos k s).le)]
    have hI_eq_s : I_fn t = ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), (normGradG g (γ' t k s))⁻¹ := by
      have := congr_arg ENNReal.toReal hIe; rw [ENNReal.toReal_ofReal (hInn t)] at this
      rw [this]; simpa [H_I, one_div] using hto_sum (fun _ => 1) continuous_const fun _ _ => zero_le_one
    have hJ_eq_s : J_fn t = ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), normGradG g (γ' t k s) := by
      have := congr_arg ENNReal.toReal hJe; rw [ENNReal.toReal_ofReal (hJnn t)] at this
      rw [this]
      have hs := hto_sum (fun q => normGradG g q ^ 2)
        (((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2) |>.congr fun q => (normGradG_sq g q).symm)
        fun _ _ => sq_nonneg _
      rw [show (∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), H_J (γ' t k s) / ENNReal.ofReal (normGradG g (γ' t k s))).toReal = _ from hs]
      refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun measurableSet_Ico fun s _ => by
        rw [sq, mul_div_cancel_right₀ _ (hng_pos k s).ne']
    have hJdiv_eq_s : Jdiv_fn t = J_fn t / (4 * t) := by
      have := congr_arg ENNReal.toReal hJde; rw [ENNReal.toReal_ofReal (hJdnn t)] at this
      rw [this, hJ_eq_s, Finset.sum_div]
      have hs := hto_sum (fun q => normGradG g q ^ 2 / (4 * t))
        ((((contDiff_gradGx hg_cd2).continuous.pow 2).add ((contDiff_gradGy hg_cd2).continuous.pow 2) |>.congr fun q => (normGradG_sq g q).symm).div_const (4 * t))
        fun _ _ => div_nonneg (sq_nonneg _) (by positivity)
      have hrep : (∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), H_Jdiv (γ' t k s) / ENNReal.ofReal (normGradG g (γ' t k s))) =
          ∑ k : Fin (m' t), ∫⁻ s in Ico (0 : ℝ) (L' t k), ENNReal.ofReal (normGradG g (γ' t k s) ^ 2 / (4 * t)) / ENNReal.ofReal (normGradG g (γ' t k s)) :=
        Finset.sum_congr rfl fun k _ => setLIntegral_congr_fun measurableSet_Ico fun s _ => by
          dsimp [H_Jdiv]; rw [(hγ'_mem t ht k s).2]
      rw [hrep, hs]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ico fun s _ => by
          have hn' := (hng_pos k s).ne'; field_simp [hn', ht_pos.ne']
    have hK_eq_s : tK_fn t / t = ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s) := by
      have htK_eq : tK_fn t = t * ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s) := by
        have := congr_arg ENNReal.toReal hKe; rw [ENNReal.toReal_ofReal (hKnn t)] at this
        rw [this, Finset.mul_sum]
        have hterm : ∀ k : Fin (m' t),
            ∫⁻ s in Ico (0 : ℝ) (L' t k), H_tK (γ' t k s) / ENNReal.ofReal (normGradG g (γ' t k s)) =
            ENNReal.ofReal (t * ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s)) := fun k => by
          rw [← integral_const_mul]
          have hc : Continuous (fun s => t * (vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s))) :=
            continuous_const.mul (((hvτ_c k).pow 2).div (hng_cont k) fun s => (hng_pos k s).ne')
          rw [ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ico fun s _ => by positivity [ht_pos, hng_pos k s])]
          refine setLIntegral_congr_fun measurableSet_Ico fun s _ => by
            dsimp [H_tK]; rw [(hγ'_mem t ht k s).2, ← ENNReal.ofReal_div_of_pos (hng_pos k s)]; congr 1; ring
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg ht_pos.le (setIntegral_nonneg measurableSet_Ico fun s _ => div_nonneg (sq_nonneg _) (hng_pos k s).le),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => mul_nonneg ht_pos.le (setIntegral_nonneg measurableSet_Ico fun s _ => div_nonneg (sq_nonneg _) (hng_pos k s).le))]
      rw [htK_eq, mul_div_cancel_left₀ _ ht_pos.ne']
    -- Reusable Cauchy-Schwarz on `Γ_t`: `(∑_k ∫ f / |∇g|)^2 ≤ (∑_k ∫ f^2 / |∇g|) * I_fn t`
    have hcs_level : ∀ (f : Fin (m' t) → ℝ → ℝ), (∀ k, Continuous (f k)) →
        (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), f k s / normGradG g (γ' t k s)) ^ 2 ≤
        (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), f k s ^ 2 / normGradG g (γ' t k s)) * I_fn t := by
      intro f hfc
      rw [hI_eq_s]
      have hquad : ∀ α : ℝ, 0 ≤
          α ^ 2 * (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), (normGradG g (γ' t k s))⁻¹) -
          2 * α * (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), f k s / normGradG g (γ' t k s)) +
          (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), f k s ^ 2 / normGradG g (γ' t k s)) := fun α => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun k _ => ?_
        have hi1 : IntegrableOn (fun s => (normGradG g (γ' t k s))⁻¹) (Ico 0 (L' t k)) :=
          ((hng_cont k).inv₀ fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi2 : IntegrableOn (fun s => f k s / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
          ((hfc k).div (hng_cont k) fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi3 : IntegrableOn (fun s => f k s ^ 2 / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
          (((hfc k).pow 2).div (hng_cont k) fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi12 : IntegrableOn (fun s => α ^ 2 * (normGradG g (γ' t k s))⁻¹ - 2 * α * (f k s / normGradG g (γ' t k s))) (Ico 0 (L' t k)) :=
          (hi1.const_mul (α ^ 2)).sub (hi2.const_mul (2 * α))
        rw [← integral_const_mul (α ^ 2), ← integral_const_mul (2 * α),
          ← integral_sub (hi1.const_mul (α ^ 2)) (hi2.const_mul (2 * α)),
          ← integral_add hi12 hi3]
        refine setIntegral_nonneg measurableSet_Ico fun s _ => ?_
        have : α ^ 2 * (normGradG g (γ' t k s))⁻¹ - 2 * α * (f k s / normGradG g (γ' t k s)) +
            f k s ^ 2 / normGradG g (γ' t k s) = (α - f k s) ^ 2 / normGradG g (γ' t k s) := by
          field_simp [(hng_pos k s).ne']; ring
        rw [this]; exact div_nonneg (sq_nonneg _) (hng_pos k s).le
      have hdisc : ∀ {a b c : ℝ}, 0 < a → (∀ α : ℝ, 0 ≤ α ^ 2 * a - 2 * α * b + c) → b ^ 2 ≤ c * a := by
        intro a b c ha hq
        have h0 := hq (b / a)
        have heq : (b / a) ^ 2 * a - 2 * (b / a) * b + c = (c * a - b ^ 2) / a := by
          field_simp [ha.ne']; ring
        rw [heq, div_nonneg_iff] at h0
        rcases h0 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith only [h, ha]
      exact hdisc (by rw [← hI_eq_s]; exact hIpos) hquad
    have hB_diff_eq : Bp_fn t - Bn_fn t = ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), Bfn (γ' t k s) / normGradG g (γ' t k s) := by
      have hp := congr_arg ENNReal.toReal hBpe; rw [ENNReal.toReal_ofReal (hBpnn t)] at hp
      have hm := congr_arg ENNReal.toReal hBne; rw [ENNReal.toReal_ofReal (hBnnn t)] at hm
      rw [hp, hm, hto_sum (fun q => max (Bfn q) 0) (hB_cont.max continuous_const) fun _ _ => le_max_right _ _,
        hto_sum (fun q => max (-Bfn q) 0) (hB_cont.neg.max continuous_const) fun _ _ => le_max_right _ _,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi1 : IntegrableOn (fun s => max (Bfn (γ' t k s)) 0 / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
        ((hB_cont.comp (hcd_t k).continuous).max continuous_const |>.div (hng_cont k) fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      have hi2 : IntegrableOn (fun s => max (-Bfn (γ' t k s)) 0 / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
        ((hB_cont.comp (hcd_t k).continuous).neg.max continuous_const |>.div (hng_cont k) fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
      rw [← sub_div]; congr 1
      rcases le_total 0 (Bfn (γ' t k s)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
      · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
    have hB2_eq_s : B2_fn t = ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), Bfn (γ' t k s) ^ 2 / normGradG g (γ' t k s) := by
      have := congr_arg ENNReal.toReal hB2e; rw [ENNReal.toReal_ofReal (hB2nn t)] at this
      rw [this]; exact hto_sum (fun q => Bfn q ^ 2) (hB_cont.pow 2) fun _ _ => sq_nonneg _
    have hB_cs : (Bp_fn t - Bn_fn t) ^ 2 ≤ B2_fn t * I_fn t := by
      rw [hB_diff_eq, hB2_eq_s]; exact hcs_level (fun k s => Bfn (γ' t k s)) fun k => hB_cont.comp (hcd_t k).continuous
    have hiso := sublevel_isoper_ineq hg_cd2 (hbd_U t ht) (hreg_U t ht)
      hL_t hcd_t (hγ'_per t ht) (hγ'_mem t ht) (hγ'_der t ht) (hγ'_inj t ht) (hγ'_disj t ht) (hγ'_cov t ht)
    rw [← hJ_eq_s, ← hI_eq_s] at hiso
    have hcirc_cs : (2 * Real.pi * |((n : ℝ) - flux t)|) ^ 2 ≤ J_fn t * tK_fn t / t := by
      have hcirc := sublevel_circulation hA1 hA2 hR ht_pos ht.1.2 hbd hwind (hreg_U t ht)
        hL_t hcd_t (hγ'_per t ht) (hγ'_mem t ht) (hγ'_der t ht) (hγ'_inj t ht) (hγ'_disj t ht) (hγ'_cov t ht)
      have hcirc' : ∑ k : Fin (m' t), ∫ s in (0 : ℝ)..L' t k, vτ (γ' t k s) =
          2 * Real.pi * (n : ℝ) - ∫ p in sublevel2 g R t, Bfn p := hcirc
      have hcirc_eq : ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s) = 2 * Real.pi * ((n : ℝ) - flux t) := by
        have h1 : ∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s) =
            ∑ k : Fin (m' t), ∫ s in (0 : ℝ)..L' t k, vτ (γ' t k s) :=
          Finset.sum_congr rfl fun k _ => by
            rw [intervalIntegral.integral_of_le (hL_t k).le]
            exact setIntegral_congr_set Ico_ae_eq_Ioc
        rw [h1, hcirc']; dsimp only [flux]; field_simp [Real.pi_ne_zero]
      have hquad : ∀ α : ℝ, 0 ≤
          α ^ 2 * J_fn t - 2 * α * (∑ k : Fin (m' t), ∫ s in Ico (0 : ℝ) (L' t k), vτ (γ' t k s)) + (tK_fn t / t) := fun α => by
        rw [hJ_eq_s, hK_eq_s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun k _ => ?_
        have hi1 : IntegrableOn (fun s => normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
          (hng_cont k).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi2 : IntegrableOn (fun s => vτ (γ' t k s)) (Ico 0 (L' t k)) :=
          (hvτ_c k).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi3 : IntegrableOn (fun s => vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s)) (Ico 0 (L' t k)) :=
          (((hvτ_c k).pow 2).div (hng_cont k) fun s => (hng_pos k s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
        have hi12 : IntegrableOn (fun s => α ^ 2 * normGradG g (γ' t k s) - 2 * α * vτ (γ' t k s)) (Ico 0 (L' t k)) :=
          (hi1.const_mul (α ^ 2)).sub (hi2.const_mul (2 * α))
        rw [← integral_const_mul (α ^ 2), ← integral_const_mul (2 * α),
          ← integral_sub (hi1.const_mul (α ^ 2)) (hi2.const_mul (2 * α)),
          ← integral_add hi12 hi3]
        refine setIntegral_nonneg measurableSet_Ico fun s _ => ?_
        have : α ^ 2 * normGradG g (γ' t k s) - 2 * α * vτ (γ' t k s) + vτ (γ' t k s) ^ 2 / normGradG g (γ' t k s) =
            (α * normGradG g (γ' t k s) - vτ (γ' t k s)) ^ 2 / normGradG g (γ' t k s) := by
          field_simp [(hng_pos k s).ne']; ring
        rw [this]; exact div_nonneg (sq_nonneg _) (hng_pos k s).le
      have hs_pos : 0 < sArea t := by
        rw [← hs0]; exact hS_strict ⟨le_rfl, sq_nonneg t₀⟩ (Ioo_subset_Icc_self ht.1) ht_pos
      have hJpos : 0 < J_fn t := by
        by_contra h; push Not at h
        have hnp : J_fn t * I_fn t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hIpos.le
        have hpos : 0 < 4 * Real.pi * sArea t := mul_pos (mul_pos (by norm_num) Real.pi_pos) hs_pos
        linarith only [hiso, hnp, hpos]
      let Cval := 2 * Real.pi * ((n : ℝ) - flux t)
      have h0 := hquad (Cval / J_fn t)
      rw [hcirc_eq] at h0
      have heq : (Cval / J_fn t) ^ 2 * J_fn t - 2 * (Cval / J_fn t) * Cval + tK_fn t / t =
          (J_fn t * (tK_fn t / t) - Cval ^ 2) / J_fn t := by field_simp [hJpos.ne']; ring
      rw [heq, div_nonneg_iff] at h0
      have hsq_le : Cval ^ 2 ≤ J_fn t * (tK_fn t / t) := by
        rcases h0 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith only [h, hJpos]
      have hC_sq : (2 * Real.pi * |((n : ℝ) - flux t)|) ^ 2 = Cval ^ 2 := by
        dsimp [Cval]; rw [mul_pow, mul_pow, sq_abs]; ring
      rw [hC_sq, show J_fn t * tK_fn t / t = J_fn t * (tK_fn t / t) by ring]; exact hsq_le
    exact ⟨hIpos, hiso, hJdiv_eq_s, hB_cs, hcirc_cs⟩
  -- Flux difference formula: `flux b - flux a = (1/(2π)) * ∫_{Ioo a b ∩ Ureg} (Bp_fn - Bn_fn)`
  have hflux_diff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
      flux b - flux a = (1 / (2 * Real.pi)) * ∫ t in Ioo a b ∩ Ureg, (Bp_fn t - Bn_fn t) :=
    fun ha hab hb => poly_disk_flux_diff hg_cd2.continuous hB_cont hUreg_open hbad_null hcrit_null hg_cd2
      hBpint hBnint hBpeq hBneq ha hab hb
  -- Total energy bound on `Ureg`:
  have hE_tot_bd : (∫ t in Ureg, Jdiv_fn t) + (∫ t in Ureg, tK_fn t) + (∫ t in Ureg, B2_fn t) +
      (∫ t in Ureg, ell * (1 - t) ^ 2 / 4 * I_fn t) ≤ 2 * ∫ p in ball2 R, dens2 p :=
    poly_disk_energy_bd hell ht₀ ht₀1 hg_cd2.continuous hB_cont hdens2_nn hdens2_int
      hng_m hvτ_m hUreg_open sdiff_subset hγ'_mem hcoarea hpt_bd hIm hInn hIint hIae
      hJdeq hKeq hB2eq hfin_Jdiv hfin_tK hfin_B2
  -- For any `r₀ ∈ (0, R₀)` and `r₂ > R₀`, build `(v_ext, u_ext)` on `[r₀/2, 2r₂]` and apply

  have hflux_0 : flux 0 = 0 := by
    dsimp [flux]
    have he : sublevel2 g R 0 = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
      not_lt.mpr (by dsimp [g]; positivity) hp.2
    rw [he, setIntegral_empty, mul_zero]
  have hflux_bd : ∀ t ∈ Icc 0 (t₀ ^ 2), |flux t| ≤ MB' / (2 * Real.pi) * sArea t := fun t _ => by
    dsimp [flux, sArea]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hsub_int : IntegrableOn Bfn (sublevel2 g R t) :=
      (hB_cont.continuousOn.integrableOn_compact (isCompact_closedBall2 R)).mono_set fun (p : ℝ × ℝ) (hp : p ∈ _) => show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hsub_int.norm
        ((integrableOn_const (hs := (hS_fin t).ne)) : IntegrableOn (fun _ : ℝ × ℝ => MB') (sublevel2 g R t))
        ((isOpen_ball2 R).measurableSet.inter (isOpen_Iio.measurableSet.preimage hg_cd2.continuous.measurable))
        fun p hp => by simpa [Real.norm_eq_abs] using hB_bd p (show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1))
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
    linarith [show 1 / (2 * Real.pi) * ((volume (sublevel2 g R t)).toReal * MB') =
      MB' / (2 * Real.pi) * (volume (sublevel2 g R t)).toReal by ring]
  have hdens2_eq : ∫ p in ball2 R, dens2 p = ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, A1, A2) z := hdens_eq_r2.symm
  rw [hdens2_eq] at hE_tot_bd
  have hUreg_null : volume (Ioo 0 (t₀ ^ 2) \ Ureg) = 0 :=
    measure_mono_null (fun t ht => by by_contra hc; exact ht.2 ⟨ht.1, hc⟩) hCritVal_null
  exact ⟨{
    Ureg := Ureg
    hUreg_open := hUreg_open
    hUreg_sub := sdiff_subset
    hUreg_null := hUreg_null
    sArea := sArea
    flux := flux
    R₀ := R₀
    hR₀_pos := hR₀_pos
    T := T
    hT_cont := hT_cont
    hT_mem := hT_mem
    hT_strict := hT_strict
    hT_0 := hT_0
    hT_top := hT_top
    hS_T := hS_T
    hs0 := hs0
    hS_strict := hS_strict
    I_fn := I_fn
    J_fn := J_fn
    Jdiv_fn := Jdiv_fn
    tK_fn := tK_fn
    B2_fn := B2_fn
    Bp_fn := Bp_fn
    Bn_fn := Bn_fn
    MB' := MB'
    hMB'_nn := le_max_right MB 0
    hIm := hIm
    hJm := hJm
    hJdm := hJdm
    hKm := hKm
    hB2m := hB2m
    hBpm := hBpm
    hBnm := hBnm
    hInn := hInn
    hJnn := hJnn
    hJdnn := hJdnn
    hKnn := hKnn
    hB2nn := hB2nn
    hBpnn := hBpnn
    hBnnn := hBnnn
    hIout := hIout
    hIint := hIint
    hJdint := hJdint
    hKint := hKint
    hB2int := hB2int
    hBpint := hBpint
    hBnint := hBnint
    hS_int_I := hS_int_I
    hflux_0 := hflux_0
    hflux_diff := hflux_diff
    hflux_bd := hflux_bd
    hpush_lint := hpush_lint
    hlevel_ae := hlevel_ae
    hE_tot_bd := hE_tot_bd
  }⟩

end GeoSmoothTypeOne
