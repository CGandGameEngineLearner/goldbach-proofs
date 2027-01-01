import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.StereographicChart
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb

/-!
  Spherical-triangle Girard formula, exact face/edge counts (F = 2n - 4, E = 3n - 6)
  for generic spherical Delaunay triangulations (`net q Q n x`, `Q < H n`, `noFour x`),
  and total chord-triangle area bound for LB13.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD GeoCD.VertexStar MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal Matrix

private lemma dot_eq_sum3 (a c : X) : dot a c = a 0 * c 0 + a 1 * c 1 + a 2 * c 2 := by
  unfold dot; exact Fin.sum_univ_three _

private lemma measurableSet_dot_pos (u : X) : MeasurableSet {w : X | 0 < dot u w} :=
  measurableSet_lt measurable_const
    (show Continuous fun w : X => u 0 * w 0 + u 1 * w 1 + u 2 * w 2 by fun_prop |>.congr
      (fun w => (dot_eq_sum3 u w).symm) |>.measurable)

private lemma measurableSet_dot_neg (u : X) : MeasurableSet {w : X | dot u w < 0} :=
  measurableSet_lt
    (show Continuous fun w : X => u 0 * w 0 + u 1 * w 1 + u 2 * w 2 by fun_prop |>.congr
      (fun w => (dot_eq_sum3 u w).symm) |>.measurable)
    measurable_const

private lemma abs_dot_le_one' {a c : X} (ha : sphere a) (hc : sphere c) : |dot a c| ≤ 1 := by
  rw [← inner_toE3 a c]
  have h1 := abs_real_inner_le_norm (toE3 a) (toE3 c)
  have hna : ‖toE3 a‖ = 1 := by have := norm_sq_toE3 a; rw [ha] at this; nlinarith [norm_nonneg (toE3 a)]
  have hnc : ‖toE3 c‖ = 1 := by have := norm_sq_toE3 c; rw [hc] at this; nlinarith [norm_nonneg (toE3 c)]
  simpa [hna, hnc] using h1

/-- Helper: 1D angle measure of `{θ ∈ (-π, π) : cos θ > 0 ∧ cos(θ - α) > 0}` equals `π - α`. -/
lemma vol_angle_wedge {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi) :
    (volume.restrict (Ioo (-Real.pi) Real.pi)
      {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)}).toReal = Real.pi - α := by
  have heq : {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)} ∩ Ioo (-Real.pi) Real.pi =
      Ioo (α - Real.pi / 2) (Real.pi / 2) := by
    ext θ; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hlo, hhi⟩
      have hθ1 : θ < Real.pi / 2 := by
        by_contra h; push Not at h
        have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
        linarith
      have hθ0 : -Real.pi / 2 < θ := by
        by_contra h; push Not at h
        have : Real.cos θ ≤ 0 := by
          rw [← Real.cos_neg θ]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        linarith
      have hθ2 : α - Real.pi / 2 < θ := by
        by_contra h; push Not at h
        have harg_lo : -3 * Real.pi / 2 < θ - α := by linarith
        have harg_hi : θ - α ≤ -Real.pi / 2 := by linarith
        have : Real.cos (θ - α) ≤ 0 := by
          rw [← Real.cos_neg (θ - α)]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        linarith
      exact ⟨hθ2, hθ1⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hm : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)} := by
    have h1 : MeasurableSet {θ : ℝ | 0 < Real.cos θ} :=
      measurableSet_lt measurable_const Real.continuous_cos.measurable
    have h2 : MeasurableSet {θ : ℝ | 0 < Real.cos (θ - α)} :=
      measurableSet_lt measurable_const (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
    exact h1.inter h2
  rw [Measure.restrict_apply hm, heq, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Given two non-parallel unit vectors `u, v`, construct an orthonormal basis mapping
    `e₁ ↦ u`, `e₂ ↦ sin-component of v`, `e₃ ↦ unit(u × v)`. -/
lemma exists_pair_orth_map {u v : X} (hu : sphere u) (hv : sphere v)
    (habs : |dot u v| < 1) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3,
      U (toE3 ![1, 0, 0]) = toE3 u ∧
      U (toE3 ![dot u v, Real.sqrt (1 - dot u v ^ 2), 0]) = toE3 v := by
  set c : ℝ := dot u v
  have hs_pos : 0 < 1 - c ^ 2 := by have := abs_lt.mp habs; nlinarith
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hs_pos
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hs_pos.le
  let e1 : X := u
  let e2 : X := s⁻¹ • (v - c • u)
  let e3' : X := e1 ⨯₃ e2
  have he12 : dot e1 e2 = 0 := by
    have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hu
    have hc_def : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = c := by simp [c, dot, Fin.sum_univ_three]
    simp only [e1, e2, dot, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination s⁻¹ * (hc_def - c * hu')
  have he22 : sphere e2 := by
    have hc_def : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = c := by simp [c, dot, Fin.sum_univ_three]
    have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hu
    have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hv
    unfold sphere e2
    simp only [dot, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hs.ne']
    linear_combination hv' - 2 * c * hc_def + c ^ 2 * hu' - hs2
  have he13 : dot e1 e3' = 0 := by
    simp only [e1, e3', dot, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have he23 : dot e2 e3' = 0 := by
    simp only [e3', dot, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have he33 : sphere e3' := by
    have hlag : (e1 ⨯₃ e2) ⬝ᵥ (e1 ⨯₃ e2) = (e1 ⬝ᵥ e1) * (e2 ⬝ᵥ e2) - (e1 ⬝ᵥ e2) ^ 2 := by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    have h1 : e1 ⬝ᵥ e1 = 1 := hu
    have h2 : e2 ⬝ᵥ e2 = 1 := he22
    have h12 : e1 ⬝ᵥ e2 = 0 := he12
    change (e1 ⨯₃ e2) ⬝ᵥ (e1 ⨯₃ e2) = 1
    rw [hlag, h1, h2, h12]; norm_num
  -- Explicit 3×3 orthogonal LinearIsometryEquiv sending (1,0,0)↦e1, (0,1,0)↦e2, (0,0,1)↦e3'
  have hcoord : ∀ x : X, x = dot e1 x • e1 + dot e2 x • e2 + dot e3' x • e3' := by
    intro x
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![e1, e2, e3']
    have hMMT : M * Mᵀ = 1 := by
      have hu_s : e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 = 1 := by simpa [e1, sphere, dot, Fin.sum_univ_three] using hu
      have he2_s : e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using he22
      have he3_s : e3' 0 * e3' 0 + e3' 1 * e3' 1 + e3' 2 * e3' 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using he33
      have h12_s : e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 0 := by simpa [dot, Fin.sum_univ_three] using he12
      have h13_s : e1 0 * e3' 0 + e1 1 * e3' 1 + e1 2 * e3' 2 = 0 := by simpa [dot, Fin.sum_univ_three] using he13
      have h23_s : e2 0 * e3' 0 + e2 1 * e3' 1 + e2 2 * e3' 2 = 0 := by simpa [dot, Fin.sum_univ_three] using he23
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> rw [Matrix.transpose_apply]
      · change e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 = 1; exact hu_s
      · change e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 0; exact h12_s
      · change e1 0 * e3' 0 + e1 1 * e3' 1 + e1 2 * e3' 2 = 0; exact h13_s
      · change e2 0 * e1 0 + e2 1 * e1 1 + e2 2 * e1 2 = 0; linarith [h12_s]
      · change e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 = 1; exact he2_s
      · change e2 0 * e3' 0 + e2 1 * e3' 1 + e2 2 * e3' 2 = 0; exact h23_s
      · change e3' 0 * e1 0 + e3' 1 * e1 1 + e3' 2 * e1 2 = 0; linarith [h13_s]
      · change e3' 0 * e2 0 + e3' 1 * e2 1 + e3' 2 * e2 2 = 0; linarith [h23_s]
      · change e3' 0 * e3' 0 + e3' 1 * e3' 1 + e3' 2 * e3' 2 = 1; exact he3_s
    have hMTM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMT
    ext l
    have hl := congrFun (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A.mulVec x) hMTM) l
    simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hl
    have hvec : M.mulVec x = ![dot e1 x, dot e2 x, dot e3' x] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three]
    rw [hvec] at hl
    rw [← hl]
    fin_cases l
    · change (Mᵀ.mulVec ![dot e1 x, dot e2 x, dot e3' x]) 0 = (dot e1 x • e1 + dot e2 x • e2 + dot e3' x • e3') 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; dsimp only [M, Matrix.transpose, Matrix.of_apply]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · change (Mᵀ.mulVec ![dot e1 x, dot e2 x, dot e3' x]) 1 = (dot e1 x • e1 + dot e2 x • e2 + dot e3' x • e3') 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; dsimp only [M, Matrix.transpose, Matrix.of_apply]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · change (Mᵀ.mulVec ![dot e1 x, dot e2 x, dot e3' x]) 2 = (dot e1 x • e1 + dot e2 x • e2 + dot e3' x • e3') 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; dsimp only [M, Matrix.transpose, Matrix.of_apply]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let U : E3 ≃ₗᵢ[ℝ] E3 :=
    { toFun := fun w => toE3 (w 0 • e1 + w 1 • e2 + w 2 • e3')
      invFun := fun y => toE3 ![dot e1 (ofE3 y), dot e2 (ofE3 y), dot e3' (ofE3 y)]
      left_inv := fun w => by
        ext i
        have hd : ∀ (a : X), dot a (w 0 • e1 + w 1 • e2 + w 2 • e3') =
            w 0 * dot a e1 + w 1 * dot a e2 + w 2 * dot a e3' := fun a => by
          simp [dot, Fin.sum_univ_three]; ring
        have hu1 : dot e1 e1 = 1 := hu
        have hu2 : dot e2 e2 = 1 := he22
        have hu3 : dot e3' e3' = 1 := he33
        have h21 : dot e2 e1 = 0 := by rw [dot_eq_sum3] at he12 ⊢; linarith
        have h31 : dot e3' e1 = 0 := by rw [dot_eq_sum3] at he13 ⊢; linarith
        have h32 : dot e3' e2 = 0 := by rw [dot_eq_sum3] at he23 ⊢; linarith
        fin_cases i <;> simp [toE3, ofE3, hd, hu1, hu2, hu3, he12, he13, he23, h21, h31, h32]
      right_inv := fun y => by
        ext i; change (dot e1 (ofE3 y) • e1 + dot e2 (ofE3 y) • e2 + dot e3' (ofE3 y) • e3') i = ofE3 y i
        exact congrFun (hcoord (ofE3 y)).symm i
      map_add' := fun w1 w2 => by
        ext i; simp [toE3]; ring
      map_smul' := fun r w => by
        ext i; simp [toE3]; ring
      norm_map' := fun w => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖toE3 (w 0 • e1 + w 1 • e2 + w 2 • e3')‖ ^ 2 = ‖w‖ ^ 2
        rw [norm_sq_toE3, ← real_inner_self_eq_norm_sq]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial]
        simp only [sphere, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu he22 he33 he12 he13 he23 ⊢
        linear_combination w 0 ^ 2 * hu + w 1 ^ 2 * he22 + w 2 ^ 2 * he33 +
          2 * w 0 * w 1 * he12 + 2 * w 0 * w 2 * he13 + 2 * w 1 * w 2 * he23 }
  refine ⟨U, ?_, ?_⟩
  · ext i; simp [U, e1, toE3]
  · ext i
    change (c * u i + s * (s⁻¹ * (v i - c * u i)) + 0 * e3' i) = v i
    field_simp [hs.ne']; ring

/-- Measure of a single spherical lune `{w ∈ S^2 : 0 < dot u w ∧ 0 < dot v w}` under `s2Prob`. -/
lemma s2Prob_lune {u v : X} (hu : sphere u) (hv : sphere v) (habs : |dot u v| < 1) :
    (s2Prob {w : X | 0 < dot u w ∧ 0 < dot v w}).toReal =
      (Real.pi - Real.arccos (dot u v)) / (2 * Real.pi) := by
  obtain ⟨U, hU1, hU2⟩ := exists_pair_orth_map hu hv habs
  set c : ℝ := dot u v
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  set α : ℝ := Real.arccos c
  have hcos : Real.cos α = c := Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
  have hsin : Real.sin α = s := Real.sin_arccos c
  have hα0 : 0 < α := Real.arccos_pos.mpr (abs_lt.mp habs).2
  have hαpi : α < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp habs).1
  let u0 : X := ![1, 0, 0]
  let v0 : X := ![c, s, 0]
  let g : X → X := fun y => ofE3 (U (toE3 y))
  let eLp : X ≃ᵐ E3 := MeasurableEquiv.toLp 2 X
  have hg_meas : Measurable g :=
    eLp.symm.measurable.comp (U.continuous.measurable.comp eLp.measurable)
  let A : Set X := {w : X | 0 < dot u w ∧ 0 < dot v w}
  have hA_meas : MeasurableSet A := (measurableSet_dot_pos u).inter (measurableSet_dot_pos v)
  have hpre : g ⁻¹' A = {y : X | 0 < dot u0 y ∧ 0 < dot v0 y} := by
    ext y; change (0 < dot u (g y) ∧ 0 < dot v (g y)) ↔ (0 < dot u0 y ∧ 0 < dot v0 y)
    have h1 : dot u (g y) = dot u0 y := by
      rw [← inner_toE3 u (g y), ← hU1, ← inner_toE3 u0 y]; exact U.inner_map_map (toE3 u0) (toE3 y)
    have h2 : dot v (g y) = dot v0 y := by
      rw [← inner_toE3 v (g y), ← hU2, ← inner_toE3 v0 y]; exact U.inner_map_map (toE3 v0) (toE3 y)
    rw [h1, h2]
  have hmap_eq : s2Prob A = s2Prob {y : X | 0 < dot u0 y ∧ 0 < dot v0 y} := by
    conv_lhs => rw [← s2Prob_map_orth U]
    rw [Measure.map_apply hg_meas hA_meas, hpre]
  rw [hmap_eq]
  unfold s2Prob
  have hB_meas : MeasurableSet {y : X | 0 < dot u0 y ∧ 0 < dot v0 y} :=
    (measurableSet_dot_pos u0).inter (measurableSet_dot_pos v0)
  rw [smul_apply, smul_eq_mul, Measure.map_apply cyl_measurable hB_meas,
    Measure.restrict_apply (cyl_measurable hB_meas)]
  have hset : cyl ⁻¹' {y : X | 0 < dot u0 y ∧ 0 < dot v0 y} ∩
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioo (-1 : ℝ) 1 ×ˢ ({θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)} ∩ Ioo (-Real.pi) Real.pi) := by
    ext ⟨t, θ⟩
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, ht, hθ⟩
      have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      have hd1 : dot u0 (cyl (t, θ)) = Real.sqrt (1 - t ^ 2) * Real.cos θ := by
        simp [dot, u0, cyl, Fin.sum_univ_three]
      have hd2 : dot v0 (cyl (t, θ)) = Real.sqrt (1 - t ^ 2) * Real.cos (θ - α) := by
        simp only [dot, v0, cyl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.cos_sub, hcos, hsin]
        ring
      rw [hd1] at h1; rw [hd2] at h2
      exact ⟨ht, ⟨pos_of_mul_pos_right h1 hs_pos.le, pos_of_mul_pos_right h2 hs_pos.le⟩, hθ⟩
    · rintro ⟨ht, ⟨h1, h2⟩, hθ⟩
      have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      refine ⟨⟨?_, ?_⟩, ht, hθ⟩
      · simp [dot, u0, cyl, Fin.sum_univ_three]; exact mul_pos hs_pos h1
      · simp only [dot, v0, cyl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [show c * (Real.sqrt (1 - t ^ 2) * Real.cos θ) + s * (Real.sqrt (1 - t ^ 2) * Real.sin θ) =
            Real.sqrt (1 - t ^ 2) * Real.cos (θ - α) by rw [Real.cos_sub, hcos, hsin]; ring]
        simpa using mul_pos hs_pos h2
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)]
  have hw := vol_angle_wedge hα0 hαpi
  have hm_w : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)} := by
    have h1 : IsOpen {θ : ℝ | 0 < Real.cos θ} := isOpen_lt continuous_const Real.continuous_cos
    have h2 : IsOpen {θ : ℝ | 0 < Real.cos (θ - α)} :=
      isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))
    exact (h1.inter h2).measurableSet
  rw [Measure.restrict_apply hm_w] at hw
  rw [hw]; field_simp [Real.pi_ne_zero]; ring

lemma s2Prob_great_circle_zero {u : X} (hu : sphere u) :
    s2Prob {w : X | dot u w = 0} = 0 := by
  have hm : MeasurableSet {w : X | dot u w = 0} :=
    measurableSet_eq_fun (by unfold dot; fun_prop) measurable_const
  have h1 : ∫ w, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot u w) ∂s2Prob =
      (s2Prob {w : X | dot u w = 0}).toReal := by
    have : (fun w => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot u w)) =
        {w : X | dot u w = 0}.indicator 1 := by ext w; simp [indicator]
    rw [this, integral_indicator_one hm, Measure.real]
  have h2 := integral_s2Prob_dot hu (f := ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator (measurableSet_singleton 0))
    ⟨1, fun t _ => by by_cases h : t = 0 <;> simp [h]⟩
  have h0 : ∫ t in Ioo (-1 : ℝ) 1, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) t = 0 := by
    rw [setIntegral_indicator (measurableSet_singleton 0), setIntegral_const, Measure.real]
    simp
  rw [h0, mul_zero] at h2
  have := h1.symm.trans h2
  have hlt : s2Prob {w : X | dot u w = 0} ≠ ⊤ := by
    have := isProbabilityMeasure_s2Prob; exact measure_ne_top _ _
  exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right hlt

/-- Antipodal invariance of `s2Prob`. -/
lemma s2Prob_neg (A : Set X) (hA : MeasurableSet A) :
    s2Prob (Neg.neg ⁻¹' A) = s2Prob A := by
  let U : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  have h := s2Prob_map_orth U
  have hg : (fun y : X => ofE3 (U (toE3 y))) = Neg.neg := by ext y i; rfl
  rw [hg] at h
  conv_rhs => rw [← h]
  rw [Measure.map_apply measurable_neg hA]

/-- Girard's theorem for a spherical triangle cut out by 3 unit inward normals `u₁, u₂, u₃`. -/
lemma s2Prob_spherical_tri {u1 u2 u3 : X}
    (h1 : sphere u1) (h2 : sphere u2) (h3 : sphere u3)
    (h12 : |dot u1 u2| < 1) (h23 : |dot u2 u3| < 1) (h31 : |dot u3 u1| < 1) :
    4 * Real.pi * (s2Prob {w : X | 0 < dot u1 w ∧ 0 < dot u2 w ∧ 0 < dot u3 w}).toReal =
      (Real.pi - Real.arccos (dot u1 u2)) + (Real.pi - Real.arccos (dot u2 u3)) +
        (Real.pi - Real.arccos (dot u3 u1)) - Real.pi := by
  have := isProbabilityMeasure_s2Prob
  let G : Set X := {w : X | dot u1 w ≠ 0 ∧ dot u2 w ≠ 0 ∧ dot u3 w ≠ 0}
  have hGc : s2Prob Gᶜ = 0 := by
    have hsub : Gᶜ ⊆ {w | dot u1 w = 0} ∪ ({w | dot u2 w = 0} ∪ {w | dot u3 w = 0}) := by
      intro w hw; simp only [G, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not] at hw; tauto
    exact measure_mono_null hsub (measure_union_null (s2Prob_great_circle_zero h1)
      (measure_union_null (s2Prob_great_circle_zero h2) (s2Prob_great_circle_zero h3)))
  have hG_meas : MeasurableSet G :=
    (measurableSet_eq_fun (show Continuous fun w : X => u1 0 * w 0 + u1 1 * w 1 + u1 2 * w 2 by fun_prop |>.congr (fun w => (dot_eq_sum3 u1 w).symm) |>.measurable) measurable_const).compl.inter
      ((measurableSet_eq_fun (show Continuous fun w : X => u2 0 * w 0 + u2 1 * w 1 + u2 2 * w 2 by fun_prop |>.congr (fun w => (dot_eq_sum3 u2 w).symm) |>.measurable) measurable_const).compl.inter
        (measurableSet_eq_fun (show Continuous fun w : X => u3 0 * w 0 + u3 1 * w 1 + u3 2 * w 2 by fun_prop |>.congr (fun w => (dot_eq_sum3 u3 w).symm) |>.measurable) measurable_const).compl)
  let DL : X → X → Set X := fun a c =>
    {w : X | (0 < dot a w ∧ 0 < dot c w) ∨ (dot a w < 0 ∧ dot c w < 0)}
  have hDL_meas : ∀ a c : X, MeasurableSet (DL a c) := fun a c =>
    ((measurableSet_dot_pos a).inter (measurableSet_dot_pos c)).union
      ((measurableSet_dot_neg a).inter (measurableSet_dot_neg c))
  have hDL_val : ∀ a c : X, sphere a → sphere c → |dot a c| < 1 →
      (s2Prob (DL a c)).toReal = (Real.pi - Real.arccos (dot a c)) / Real.pi := by
    intro a c ha hc hac
    let P : Set X := {w | 0 < dot a w ∧ 0 < dot c w}
    let N : Set X := {w | dot a w < 0 ∧ dot c w < 0}
    have hPm : MeasurableSet P := (measurableSet_dot_pos a).inter (measurableSet_dot_pos c)
    have hNm : MeasurableSet N := (measurableSet_dot_neg a).inter (measurableSet_dot_neg c)
    have hdisj : Disjoint P N := Set.disjoint_left.mpr fun w hw1 hw2 => by linarith [hw1.1, hw2.1]
    have hN_eq : N = Neg.neg ⁻¹' P := by
      ext w; simp only [N, P, mem_ofPred_eq, mem_preimage]
      have hd : ∀ u : X, dot u (-w) = -dot u w := fun u => by simp [dot, Fin.sum_univ_three]
      rw [hd, hd]; constructor <;> rintro ⟨x1, x2⟩ <;> exact ⟨by linarith, by linarith⟩
    change (s2Prob (P ∪ N)).toReal = _
    rw [measure_union hdisj hNm, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hN_eq, s2Prob_neg P hPm, s2Prob_lune ha hc hac]
    ring
  let T : Set X := {w | 0 < dot u1 w ∧ 0 < dot u2 w ∧ 0 < dot u3 w}
  let Tn : Set X := {w | dot u1 w < 0 ∧ dot u2 w < 0 ∧ dot u3 w < 0}
  have hTm : MeasurableSet T :=
    (measurableSet_dot_pos u1).inter ((measurableSet_dot_pos u2).inter (measurableSet_dot_pos u3))
  have hTnm : MeasurableSet Tn :=
    (measurableSet_dot_neg u1).inter ((measurableSet_dot_neg u2).inter (measurableSet_dot_neg u3))
  have hTn_eq : Tn = Neg.neg ⁻¹' T := by
    ext w; simp only [Tn, T, mem_ofPred_eq, mem_preimage]
    have hd : ∀ u : X, dot u (-w) = -dot u w := fun u => by simp [dot, Fin.sum_univ_three]
    rw [hd, hd, hd]; constructor <;> rintro ⟨x1, x2, x3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hpw : ∀ᵐ w ∂s2Prob,
      (DL u1 u2).indicator (fun _ => (1 : ℝ)) w +
      (DL u2 u3).indicator (fun _ => (1 : ℝ)) w +
      (DL u3 u1).indicator (fun _ => (1 : ℝ)) w =
      1 + 2 * (T.indicator (fun _ => (1 : ℝ)) w + Tn.indicator (fun _ => (1 : ℝ)) w) := by
    have hG_ae : ∀ᵐ w ∂s2Prob, w ∈ G := by rw [ae_iff]; exact hGc
    filter_upwards [hG_ae] with w ⟨hw1, hw2, hw3⟩
    have hs1 : dot u1 w < 0 ∨ 0 < dot u1 w := lt_or_gt_of_ne hw1
    have hs2 : dot u2 w < 0 ∨ 0 < dot u2 w := lt_or_gt_of_ne hw2
    have hs3 : dot u3 w < 0 ∨ 0 < dot u3 w := lt_or_gt_of_ne hw3
    rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2' <;> rcases hs3 with h3' | h3' <;>
    simp [DL, T, Tn, indicator, h1', h2', h3', not_lt_of_gt h1', not_lt_of_gt h2', not_lt_of_gt h3'] <;>
    norm_num
  have hint : ∀ (S : Set X), MeasurableSet S → Integrable (S.indicator fun _ => (1 : ℝ)) s2Prob :=
    fun S hS => (integrable_const (1 : ℝ)).indicator hS
  have heq := integral_congr_ae hpw
  have hi1 : ∀ (S : Set X), MeasurableSet S →
      ∫ w, S.indicator (fun _ => (1 : ℝ)) w ∂s2Prob = (s2Prob S).toReal := fun S hS => by
    change ∫ w, S.indicator 1 w ∂s2Prob = (s2Prob S).toReal
    rw [integral_indicator_one hS, Measure.real]
  have hlhs : ∫ w, ((DL u1 u2).indicator (fun _ => (1 : ℝ)) w +
      (DL u2 u3).indicator (fun _ => (1 : ℝ)) w +
      (DL u3 u1).indicator (fun _ => (1 : ℝ)) w) ∂s2Prob =
      (s2Prob (DL u1 u2)).toReal + (s2Prob (DL u2 u3)).toReal + (s2Prob (DL u3 u1)).toReal := by
    have hi12 := hint _ (hDL_meas u1 u2)
    have hi23 := hint _ (hDL_meas u2 u3)
    have hi31 := hint _ (hDL_meas u3 u1)
    have ha1 := integral_add (hi12.add hi23) hi31
    have ha2 := integral_add hi12 hi23
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, hi1 _ (hDL_meas u1 u2), hi1 _ (hDL_meas u2 u3), hi1 _ (hDL_meas u3 u1)]
  have hrhs : ∫ w, (1 + 2 * (T.indicator (fun _ => (1 : ℝ)) w + Tn.indicator (fun _ => (1 : ℝ)) w)) ∂s2Prob =
      1 + 2 * ((s2Prob T).toReal + (s2Prob Tn).toReal) := by
    have hiT := hint _ hTm
    have hiTn := hint _ hTnm
    have ha1 := integral_add (integrable_const (1 : ℝ)) ((hiT.add hiTn).const_mul 2)
    have ha2 := integral_add hiT hiTn
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul, ha2, hi1 _ hTm, hi1 _ hTnm]
  rw [hlhs, hrhs] at heq
  rw [hDL_val u1 u2 h1 h2 h12, hDL_val u2 u3 h2 h3 h23, hDL_val u3 u1 h3 h1 h31,
    hTn_eq, s2Prob_neg T hTm] at heq
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at heq
  linarith

private lemma eq_zero_of_orth_frame (U : E3 ≃ₗᵢ[ℝ] E3) {u1 u2 u3 v : X}
    (h1 : u1 = ofE3 (U (toE3 ![1, 0, 0]))) (h2 : u2 = ofE3 (U (toE3 ![0, 1, 0])))
    (h3 : u3 = ofE3 (U (toE3 ![0, 0, 1])))
    (o1 : dot v u1 = 0) (o2 : dot v u2 = 0) (o3 : dot v u3 = 0) : v = 0 := by
  let e : E3 := U.symm (toE3 v)
  have he_dot : ∀ (q w : X), q = ofE3 (U (toE3 w)) → dot w (ofE3 e) = dot q v := fun q w hq => by
    rw [← inner_toE3, toE3_ofE3, ← U.inner_map_map, show U e = toE3 v by simp [e],
      ← toE3_ofE3 (U (toE3 w)), ← hq, inner_toE3]
  have hsym : ∀ q : X, dot q v = dot v q := fun q => by simp [dot, mul_comm]
  have he0 : e 0 = 0 := by
    have ha := he_dot u1 ![1, 0, 0] h1
    rw [hsym, o1, dot_eq_sum3] at ha
    simp [ofE3] at ha; exact ha
  have he1 : e 1 = 0 := by
    have ha := he_dot u2 ![0, 1, 0] h2
    rw [hsym, o2, dot_eq_sum3] at ha
    simp [ofE3] at ha; exact ha
  have he2 : e 2 = 0 := by
    have ha := he_dot u3 ![0, 0, 1] h3
    rw [hsym, o3, dot_eq_sum3] at ha
    simp [ofE3] at ha; exact ha
  have hzero : e = 0 := by ext r; fin_cases r <;> assumption
  have hv0 : toE3 v = 0 := by rw [show toE3 v = U e by simp [e], hzero, map_zero]
  exact (WithLp.equiv 2 X).symm.injective hv0

private lemma bad_angle_finite (u1 u2 v : X) (hne : dot v u1 ≠ 0 ∨ dot v u2 ≠ 0) :
    ({θ : ℝ | dot v (Real.cos θ • u1 + Real.sin θ • u2) = 0} ∩ Ioo (-Real.pi) Real.pi).Finite := by
  set a := dot v u1
  set c := dot v u2
  let z : ℂ := ⟨a, c⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr fun hz =>
    hne.elim (fun h => h (congrArg Complex.re hz)) (fun h => h (congrArg Complex.im hz))
  set φ := Complex.arg z
  have hsub : {θ : ℝ | dot v (Real.cos θ • u1 + Real.sin θ • u2) = 0} ∩ Ioo (-Real.pi) Real.pi ⊆
      {φ + Real.pi / 2, φ - Real.pi / 2, φ + 3 * Real.pi / 2, φ - 3 * Real.pi / 2} := by
    rintro θ ⟨hz, hlo, hhi⟩
    have hd : dot v (Real.cos θ • u1 + Real.sin θ • u2) = ‖z‖ * Real.cos (θ - φ) := by
      have hcos_a : ‖z‖ * Real.cos φ = a := Complex.norm_mul_cos_arg z
      have hsin_a : ‖z‖ * Real.sin φ = c := Complex.norm_mul_sin_arg z
      rw [Real.cos_sub]
      have h1 : dot v (Real.cos θ • u1 + Real.sin θ • u2) = a * Real.cos θ + c * Real.sin θ := by
        simp only [a, c, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, ← hcos_a, ← hsin_a]; ring
    change dot v (Real.cos θ • u1 + Real.sin θ • u2) = 0 at hz
    rw [hd, mul_eq_zero] at hz
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (hz.resolve_left hzn.ne')
    have hφ_lo : -Real.pi < φ := Complex.neg_pi_lt_arg z
    have hφ_hi : φ ≤ Real.pi := Complex.arg_le_pi z
    have hk_bd : -2 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra h'; have : (k : ℝ) ≤ -3 := by exact_mod_cast (by omega : k ≤ -3)
        nlinarith [Real.pi_pos]
      · by_contra h'; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith [Real.pi_pos]
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hk_cases with rfl | rfl | rfl | rfl
    · right; right; right; push_cast at hk; linarith
    · right; left; push_cast at hk; linarith
    · left; push_cast at hk; linarith
    · right; right; left; push_cast at hk; linarith
  exact (Set.toFinite _).subset hsub

private lemma integral_cos_wedge_shift (φ1 φ2 : ℝ) (habs : |Real.cos (φ2 - φ1)| < 1) :
    ∫ θ in Ioo (-Real.pi) Real.pi,
      {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)}.indicator (fun _ => (1 : ℝ)) θ =
      Real.pi - Real.arccos (Real.cos (φ2 - φ1)) := by
  set α := Real.arccos (Real.cos (φ2 - φ1))
  have hα0 : 0 < α := Real.arccos_pos.mpr (abs_lt.mp habs).2
  have hαpi : α < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp habs).1
  have hα_cos : Real.cos α = Real.cos (φ2 - φ1) :=
    Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
  have hα_sin : Real.sin α = Real.sqrt (1 - Real.cos (φ2 - φ1) ^ 2) := Real.sin_arccos _
  have hpyth : Real.sin (φ2 - φ1) ^ 2 = 1 - Real.cos (φ2 - φ1) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (φ2 - φ1); linarith
  have hsin_ne : Real.sin (φ2 - φ1) ≠ 0 := by
    intro h0; rw [h0] at hpyth
    have h1 : |Real.cos (φ2 - φ1)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, show Real.cos (φ2 - φ1) ^ 2 = 1 by linarith, Real.sqrt_one]
    linarith
  let f : ℝ → ℝ := {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)}.indicator (fun _ => (1 : ℝ))
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
    have h1 : Real.cos (θ + 2 * Real.pi - φ1) = Real.cos (θ - φ1) := by
      rw [show θ + 2 * Real.pi - φ1 = (θ - φ1) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have h2 : Real.cos (θ + 2 * Real.pi - φ2) = Real.cos (θ - φ2) := by
      rw [show θ + 2 * Real.pi - φ2 = (θ - φ2) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    dsimp only [f]
    by_cases hm : 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)
    · have hm' : θ + 2 * Real.pi ∈ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
        change 0 < Real.cos (θ + 2 * Real.pi - φ1) ∧ 0 < Real.cos (θ + 2 * Real.pi - φ2); rwa [h1, h2]
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
    · have hm' : θ + 2 * Real.pi ∉ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
        change ¬(0 < Real.cos (θ + 2 * Real.pi - φ1) ∧ 0 < Real.cos (θ + 2 * Real.pi - φ2)); rwa [h1, h2]
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  have hshift_eq : ∫ θ in Ioo (-Real.pi) Real.pi, f θ = ∫ t in Ioo (-Real.pi) Real.pi, f (φ1 + t) := by
    have h1 : ∫ θ in Ioo (-Real.pi) Real.pi, f θ = ∫ θ in (-Real.pi)..Real.pi, f θ := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h2 : ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in (φ1 - Real.pi)..(φ1 + Real.pi), f θ := by
      have hp := hf_per.intervalIntegral_add_eq (-Real.pi) (φ1 - Real.pi)
      rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring,
        show φ1 - Real.pi + 2 * Real.pi = φ1 + Real.pi by ring] at hp
    rw [h1, h2, show φ1 - Real.pi = φ1 + -Real.pi by ring,
      ← intervalIntegral.integral_comp_add_left f φ1 (a := -Real.pi) (b := Real.pi),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hm_wedge : MeasurableSet {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)} := by
    have h1 : IsOpen {t : ℝ | 0 < Real.cos t} := isOpen_lt continuous_const Real.continuous_cos
    have h2 : IsOpen {t : ℝ | 0 < Real.cos (t - α)} :=
      isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))
    exact (h1.inter h2).measurableSet
  have hint_w : ∫ t in Ioo (-Real.pi) Real.pi,
      {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)}.indicator (fun _ => (1 : ℝ)) t =
      Real.pi - α := by
    change ∫ t in Ioo (-Real.pi) Real.pi, {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)}.indicator 1 t = _
    rw [integral_indicator_one hm_wedge, Measure.real, vol_angle_wedge hα0 hαpi]
  change ∫ θ in Ioo (-Real.pi) Real.pi, f θ = Real.pi - α
  rw [hshift_eq]
  by_cases hsp : 0 < Real.sin (φ2 - φ1)
  · have hs_eq : Real.sin (φ2 - φ1) = Real.sin α := by
      rw [hα_sin, ← hpyth, Real.sqrt_sq hsp.le]
    have hrew : ∀ t, f (φ1 + t) = {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)}.indicator (fun _ => (1 : ℝ)) t := by
      intro t
      have h1' : Real.cos (φ1 + t - φ1) = Real.cos t := by congr 1; ring
      have h2' : Real.cos (φ1 + t - φ2) = Real.cos (t - α) := by
        rw [show φ1 + t - φ2 = t - (φ2 - φ1) by ring, Real.cos_sub t (φ2 - φ1), Real.cos_sub t α, hα_cos, hs_eq]
      change {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)}.indicator (fun _ => (1 : ℝ)) (φ1 + t) = _
      by_cases hm : 0 < Real.cos t ∧ 0 < Real.cos (t - α)
      · have hm' : φ1 + t ∈ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
          change 0 < Real.cos (φ1 + t - φ1) ∧ 0 < Real.cos (φ1 + t - φ2); rwa [h1', h2']
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
      · have hm' : φ1 + t ∉ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
          change ¬(0 < Real.cos (φ1 + t - φ1) ∧ 0 < Real.cos (φ1 + t - φ2)); rwa [h1', h2']
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
    simp_rw [hrew]; exact hint_w
  · have hsn : Real.sin (φ2 - φ1) < 0 := lt_of_le_of_ne (le_of_not_gt hsp) hsin_ne
    have hs_eq : Real.sin (φ2 - φ1) = -Real.sin α := by
      rw [hα_sin, ← hpyth, Real.sqrt_sq_eq_abs, abs_of_neg hsn, neg_neg]
    let gW : ℝ → ℝ := {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)}.indicator (fun _ => (1 : ℝ))
    have hrew : ∀ t, f (φ1 + t) = gW (-t) := by
      intro t
      have h1' : Real.cos (φ1 + t - φ1) = Real.cos (-t) := by
        rw [show φ1 + t - φ1 = t by ring, Real.cos_neg]
      have h2' : Real.cos (φ1 + t - φ2) = Real.cos ((-t) - α) := by
        rw [show φ1 + t - φ2 = t - (φ2 - φ1) by ring, Real.cos_sub t (φ2 - φ1), Real.cos_sub (-t) α,
          Real.cos_neg, Real.sin_neg, hα_cos, hs_eq]; ring
      change {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)}.indicator (fun _ => (1 : ℝ)) (φ1 + t) = _
      by_cases hm : 0 < Real.cos (-t) ∧ 0 < Real.cos ((-t) - α)
      · have hm' : φ1 + t ∈ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
          change 0 < Real.cos (φ1 + t - φ1) ∧ 0 < Real.cos (φ1 + t - φ2); rwa [h1', h2']
        have hm'' : -t ∈ {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)} := hm
        dsimp only [gW]; rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm'']
      · have hm' : φ1 + t ∉ {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)} := by
          change ¬(0 < Real.cos (φ1 + t - φ1) ∧ 0 < Real.cos (φ1 + t - φ2)); rwa [h1', h2']
        have hm'' : -t ∉ {t : ℝ | 0 < Real.cos t ∧ 0 < Real.cos (t - α)} := hm
        dsimp only [gW]; rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm'']
    simp_rw [hrew]
    have heq_neg : ∫ t in Ioo (-Real.pi) Real.pi, gW (-t) = ∫ t in Ioo (-Real.pi) Real.pi, gW t := by
      have h1 : ∫ t in Ioo (-Real.pi) Real.pi, gW (-t) = ∫ t in Ioc (-Real.pi) Real.pi, gW (-t) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
      have h2 : ∫ t in Ioo (-Real.pi) Real.pi, gW t = ∫ t in Ioc (-Real.pi) Real.pi, gW t :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [h1, h2, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_comp_neg gW, neg_neg]
    rw [heq_neg]; exact hint_w

/-- Inward unit normal of face edge `(i, j)` with respect to opposite vertex `k`. -/
noncomputable def faceNormal {n : ℕ} (x : Fin n → X) (i j k : Fin n) : X :=
  let raw := (x j - x i) ⨯₃ (x i)
  let sg : ℝ := if 0 < dot raw (x k) then 1 else -1
  (chord raw 0)⁻¹ • (sg • raw)

/-- Open spherical triangle bounded by the three inward edge normals of face `(i, j, k)`. -/
noncomputable def faceTriSet {n : ℕ} (x : Fin n → X) (i j k : Fin n) : Set X :=
  {w : X | 0 < dot (faceNormal x j k i) w ∧ 0 < dot (faceNormal x k i j) w ∧ 0 < dot (faceNormal x i j k) w}

/-- Spherical interior angle of face `(i, j, k)` at vertex `i`. -/
noncomputable def faceAngle {n : ℕ} (x : Fin n → X) (i j k : Fin n) : ℝ :=
  Real.pi - Real.arccos (dot (faceNormal x k i j) (faceNormal x i j k))

lemma faceNormal_spec {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) {i j k : Fin n} (hf : face x i j k) :
    sphere (faceNormal x i j k) ∧ dot (faceNormal x i j k) (x i) = 0 ∧
    dot (faceNormal x i j k) (x j) = 0 ∧ 0 < dot (faceNormal x i j k) (x k) := by
  have hD : D (x i) (x j) (x k) ≠ 0 := hf.det_ne hx hQ
  let raw := (x j - x i) ⨯₃ (x i)
  have hraw_eq : raw = x j ⨯₃ x i := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
  have hraw_dot : dot raw (x k) = -D (x i) (x j) (x k) := by
    rw [hraw_eq]; unfold D dot; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
  have hne : dot raw (x k) ≠ 0 := by rw [hraw_dot]; exact neg_ne_zero.mpr hD
  have hraw_ne : raw ≠ 0 := fun h0 => hne (by simp [h0, dot])
  have hlen_pos : 0 < chord raw 0 := chord_pos_of_ne hraw_ne
  set sg : ℝ := if 0 < dot raw (x k) then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
  have hsg_pos : 0 < sg * dot raw (x k) := by
    dsimp [sg]; split_ifs with h <;> [linarith; linarith [lt_of_le_of_ne (le_of_not_gt h) hne]]
  have hnf : faceNormal x i j k = ((chord raw 0)⁻¹ * sg) • raw := by
    ext l; change (chord raw 0)⁻¹ * (sg * raw l) = (chord raw 0)⁻¹ * sg * raw l; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnf]; unfold sphere
    have hsq : dot raw raw = chord raw 0 ^ 2 := by rw [chord_sq]; simp [dot, dotProduct]
    rw [dot_eq_sum3] at hsq ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    have : (chord raw 0)⁻¹ * sg * raw 0 * ((chord raw 0)⁻¹ * sg * raw 0) +
        (chord raw 0)⁻¹ * sg * raw 1 * ((chord raw 0)⁻¹ * sg * raw 1) +
        (chord raw 0)⁻¹ * sg * raw 2 * ((chord raw 0)⁻¹ * sg * raw 2) =
        (chord raw 0 ^ 2)⁻¹ * sg ^ 2 * (raw 0 * raw 0 + raw 1 * raw 1 + raw 2 * raw 2) := by ring
    rw [this, hsq, hsg_sq]; field_simp [hlen_pos.ne']
  · rw [hnf]
    have h0 : dot raw (x i) = 0 := by rw [hraw_eq]; simp [dot, Fin.sum_univ_three, cross_apply]; ring
    rw [dot_eq_sum3] at h0 ⊢; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (chord raw 0)⁻¹ * sg * h0
  · rw [hnf]
    have h0 : dot raw (x j) = 0 := by rw [hraw_eq]; simp [dot, Fin.sum_univ_three, cross_apply]; ring
    rw [dot_eq_sum3] at h0 ⊢; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (chord raw 0)⁻¹ * sg * h0
  · rw [hnf]
    rw [dot_eq_sum3] at hsg_pos ⊢; simp only [Pi.smul_apply, smul_eq_mul]
    have : (chord raw 0)⁻¹ * sg * raw 0 * x k 0 + (chord raw 0)⁻¹ * sg * raw 1 * x k 1 +
        (chord raw 0)⁻¹ * sg * raw 2 * x k 2 =
        (chord raw 0)⁻¹ * (sg * (raw 0 * x k 0 + raw 1 * x k 1 + raw 2 * x k 2)) := by ring
    rw [this]; exact mul_pos (inv_pos.mpr hlen_pos) hsg_pos

private lemma wedge_sum_ae_eq_two {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x)
    (i : Fin n) (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u1 u2 : X) (wθ : ℝ → X)
    (hu1 : u1 = ofE3 (U (toE3 ![1, 0, 0])))
    (hu2 : u2 = ofE3 (U (toE3 ![0, 1, 0])))
    (hxi : x i = ofE3 (U (toE3 ![0, 0, 1])))
    (hwθ_def : ∀ θ, wθ θ = Real.cos θ • u1 + Real.sin θ • u2)
    (hwθ_sph : ∀ θ, sphere (wθ θ))
    (hwθ_orth : ∀ θ, dot (wθ θ) (x i) = 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      (∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then
          ({θ' : ℝ | 0 < dot (faceNormal x k i j) (wθ θ') ∧ 0 < dot (faceNormal x i j k) (wθ θ')}).indicator
            (fun _ => (1 : ℝ)) θ
        else 0) = 2 := by
  -- Almost every θ ∈ (-π, π) lies in exactly 2 ordered faces (i, j, k) and (i, k, j)
  let wedge : Fin n → Fin n → Set ℝ := fun j k =>
    {θ : ℝ | 0 < dot (faceNormal x k i j) (wθ θ) ∧ 0 < dot (faceNormal x i j k) (wθ θ)}
  -- Only finitely many θ ∈ (-π, π) make (x i × x m) · wθ = 0
  let badT : Set ℝ := ⋃ m : Fin n,
    if x i ⨯₃ x m = 0 then ∅ else {θ : ℝ | dot (x i ⨯₃ x m) (wθ θ) = 0}
  have hbadT_zero : volume.restrict (Ioo (-Real.pi) Real.pi) badT = 0 := by
    refine measure_iUnion_null fun m => ?_
    split_ifs with h0
    · simp
    · -- (x i × x m) lies in (x i)⊥ and is nonzero, so dot (x i × x m) (wθ θ) = R cos(θ - φ) has ≤ 2 roots in (-π, π)!
      have hfin : ({θ : ℝ | dot (x i ⨯₃ x m) (wθ θ) = 0} ∩ Ioo (-Real.pi) Real.pi).Finite := by
        let v := x i ⨯₃ x m
        have hne : dot v u1 ≠ 0 ∨ dot v u2 ≠ 0 := by
          by_contra h; push Not at h
          have hvo : dot v (x i) = 0 := by unfold v; simp [dot, Fin.sum_univ_three, cross_apply]; ring
          exact h0 (eq_zero_of_orth_frame U hu1 hu2 hxi h.1 h.2 hvo)
        exact by simpa [hwθ_def, v] using bad_angle_finite u1 u2 v hne
      have hmeas_z : MeasurableSet {θ : ℝ | dot (x i ⨯₃ x m) (wθ θ) = 0} := by
        have hc : Continuous (fun θ : ℝ => dot (x i ⨯₃ x m) (wθ θ)) := by
          have heq : (fun θ : ℝ => dot (x i ⨯₃ x m) (wθ θ)) = fun θ =>
              (x i ⨯₃ x m) 0 * (Real.cos θ * u1 0 + Real.sin θ * u2 0) +
              (x i ⨯₃ x m) 1 * (Real.cos θ * u1 1 + Real.sin θ * u2 1) +
              (x i ⨯₃ x m) 2 * (Real.cos θ * u1 2 + Real.sin θ * u2 2) := by
            ext θ; simp [dot, hwθ_def, Fin.sum_univ_three]
          rw [heq]
          exact (((Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)).const_mul _ |>.add
            (((Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)).const_mul _)).add
            (((Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)).const_mul _)
        exact measurableSet_eq_fun hc.measurable measurable_const
      rw [Measure.restrict_apply hmeas_z]; exact hfin.measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    show ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), θ ∉ badT by rw [ae_iff]; simpa using hbadT_zero]
    with θ _ hnb
  -- Sign equivalence between inward normal `faceNormal x a c d` and signed determinant ratio
  have hpos_sign : ∀ a c d : Fin n, face x a c d → ∀ v : X,
      (0 < dot (faceNormal x a c d) v ↔ 0 < ((x a ⨯₃ x c) ⬝ᵥ v) / D (x a) (x c) (x d)) := by
    intro a c d hfa v
    have hDa : D (x a) (x c) (x d) ≠ 0 := hfa.det_ne hx hQ
    let raw := (x c - x a) ⨯₃ (x a)
    have hraw : raw = x c ⨯₃ x a := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
    have hraw_d : dot raw v = -((x a ⨯₃ x c) ⬝ᵥ v) := by
      rw [hraw]; simp [dot, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have hraw_k : dot raw (x d) = -D (x a) (x c) (x d) := by
      rw [hraw]; unfold D dot; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have hlen : 0 < chord raw 0 := chord_pos_of_ne fun h0 => hDa (by
      have hz : dot raw (x d) = 0 := by simp [h0, dot]
      linarith [hraw_k, hz])
    set sg : ℝ := if 0 < dot raw (x d) then 1 else -1
    have hnf : dot (faceNormal x a c d) v = (chord raw 0)⁻¹ * (-sg * D (x a) (x c) (x d)) *
        (((x a ⨯₃ x c) ⬝ᵥ v) / D (x a) (x c) (x d)) := by
      have h1 : dot (faceNormal x a c d) v = (chord raw 0)⁻¹ * sg * dot raw v := by
        change dot ((chord raw 0)⁻¹ • (sg • raw)) v = _
        rw [dot_eq_sum3, dot_eq_sum3]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, hraw_d]
      calc (chord raw 0)⁻¹ * sg * -((x a ⨯₃ x c) ⬝ᵥ v)
          = (chord raw 0)⁻¹ * (-sg) * ((x a ⨯₃ x c) ⬝ᵥ v) := by ring
        _ = (chord raw 0)⁻¹ * (-sg) * (D (x a) (x c) (x d) * (((x a ⨯₃ x c) ⬝ᵥ v) / D (x a) (x c) (x d))) := by
            rw [mul_div_cancel₀ _ hDa]
        _ = _ := by ring
    have hfac : 0 < (chord raw 0)⁻¹ * (-sg * D (x a) (x c) (x d)) := by
      dsimp only [sg]; split_ifs with h
      · rw [hraw_k] at h; exact mul_pos (inv_pos.mpr hlen) (by linarith)
      · have hlt : dot raw (x d) < 0 := lt_of_le_of_ne (le_of_not_gt h) (by rw [hraw_k]; exact neg_ne_zero.mpr hDa)
        rw [hraw_k] at hlt; exact mul_pos (inv_pos.mpr hlen) (by linarith)
    rw [hnf]; exact mul_pos_iff_of_pos_left hfac
  have hne_sign : ∀ a c d : Fin n, face x a c d → ∀ v : X,
      dot (faceNormal x a c d) v ≠ 0 → ((x a ⨯₃ x c) ⬝ᵥ v) / D (x a) (x c) (x d) ≠ 0 := by
    intro a c d hfa v hne hz
    have hDa : D (x a) (x c) (x d) ≠ 0 := hfa.det_ne hx hQ
    have h1 : (x a ⨯₃ x c) ⬝ᵥ v = 0 := (div_eq_zero_iff.mp hz).resolve_right hDa
    let raw := (x c - x a) ⨯₃ (x a)
    have hraw : raw = x c ⨯₃ x a := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
    have hraw_d : dot raw v = -((x a ⨯₃ x c) ⬝ᵥ v) := by
      rw [hraw]; simp [dot, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    apply hne
    change dot ((chord raw 0)⁻¹ • ((if 0 < dot raw (x d) then (1 : ℝ) else -1) • raw)) v = 0
    rw [dot_eq_sum3]; simp only [Pi.smul_apply, smul_eq_mul]
    have hr0 : dot raw v = 0 := by linarith
    rw [dot_eq_sum3] at hr0
    linear_combination (chord raw 0)⁻¹ * (if 0 < dot raw (x d) then (1 : ℝ) else -1) * hr0
  have hnz_m : ∀ p : Fin n, x i ⨯₃ x p ≠ 0 → dot (x i ⨯₃ x p) (wθ θ) ≠ 0 := fun p hp hz =>
    hnb (Set.mem_iUnion.mpr ⟨p, by simpa [hp] using hz⟩)
  have hbary : ∀ (u v r : X) (a c d : ℝ), D u v r ≠ 0 →
      ((v ⨯₃ r) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = a ∧
      ((r ⨯₃ u) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = c ∧
      ((u ⨯₃ v) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = d := fun u v r a c d hD' =>
    ⟨by rw [show (v ⨯₃ r) ⬝ᵥ (a • u + c • v + d • r) = a * D u v r by
          unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          mul_div_cancel_right₀ _ hD'],
     by rw [show (r ⨯₃ u) ⬝ᵥ (a • u + c • v + d • r) = c * D u v r by
          unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          mul_div_cancel_right₀ _ hD'],
     by rw [show (u ⨯₃ v) ⬝ᵥ (a • u + c • v + d • r) = d * D u v r by
          unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          mul_div_cancel_right₀ _ hD']⟩
  have hnz_n : ∀ {j k : Fin n}, face x i j k →
      dot (faceNormal x k i j) (wθ θ) ≠ 0 ∧ dot (faceNormal x i j k) (wθ θ) ≠ 0 := by
    intro j k hf
    have hD := hf.det_ne hx hQ
    constructor
    · intro hz
      have hki : x i ⨯₃ x k ≠ 0 := fun h0 => hD (by
        rw [show (x i ⨯₃ x j) ⬝ᵥ x k = -((x i ⨯₃ x k) ⬝ᵥ x j) by
          simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring, h0, zero_dotProduct, neg_zero])
      have hne_q := hne_sign k i j hf.cycle.cycle (wθ θ)
      have h0_raw : (x k ⨯₃ x i) ⬝ᵥ wθ θ = 0 := by
        let raw := (x i - x k) ⨯₃ x k
        have hraw : raw = -(x k ⨯₃ x i) := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
        have hraw_d : dot raw (wθ θ) = -((x k ⨯₃ x i) ⬝ᵥ wθ θ) := by
          rw [hraw]; simp [dot, dotProduct, Fin.sum_univ_three]
        have hlen : 0 < chord raw 0 := chord_pos_of_ne fun h0 => hki (by
          have : x k ⨯₃ x i = 0 := by have := hraw; rw [h0] at this; exact neg_eq_zero.mp this.symm
          ext l; have := congrFun this l; fin_cases l <;> simp [cross_apply] at this ⊢ <;> linarith)
        change dot ((chord raw 0)⁻¹ • ((if 0 < dot raw (x j) then (1 : ℝ) else -1) • raw)) (wθ θ) = 0 at hz
        rw [dot_eq_sum3] at hz; simp only [Pi.smul_apply, smul_eq_mul] at hz
        have hfac_ne : (chord raw 0)⁻¹ * (if 0 < dot raw (x j) then (1 : ℝ) else -1) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hlen.ne') (by split_ifs <;> norm_num)
        have hrz : dot raw (wθ θ) = 0 := by
          rw [dot_eq_sum3]
          exact (mul_eq_zero.mp (by linear_combination hz)).resolve_left hfac_ne
        linarith
      exact hnz_m k hki (by
        have : dot (x i ⨯₃ x k) (wθ θ) = -((x k ⨯₃ x i) ⬝ᵥ wθ θ) := by
          simp [dot, dotProduct, Fin.sum_univ_three, cross_apply]; ring
        linarith)
    · intro hz
      have hij : x i ⨯₃ x j ≠ 0 := fun h0 => hD (by
        rw [h0, zero_dotProduct])
      let raw := (x j - x i) ⨯₃ x i
      have hraw : raw = -(x i ⨯₃ x j) := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
      have hraw_d : dot raw (wθ θ) = -((x i ⨯₃ x j) ⬝ᵥ wθ θ) := by
        rw [hraw]; simp [dot, dotProduct, Fin.sum_univ_three]
      have hlen : 0 < chord raw 0 := chord_pos_of_ne fun h0 => hij (by
        have := hraw; rw [h0] at this; exact neg_eq_zero.mp this.symm)
      change dot ((chord raw 0)⁻¹ • ((if 0 < dot raw (x k) then (1 : ℝ) else -1) • raw)) (wθ θ) = 0 at hz
      rw [dot_eq_sum3] at hz; simp only [Pi.smul_apply, smul_eq_mul] at hz
      have hfac_ne : (chord raw 0)⁻¹ * (if 0 < dot raw (x k) then (1 : ℝ) else -1) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hlen.ne') (by split_ifs <;> norm_num)
      have hrz : dot raw (wθ θ) = 0 := by
        rw [dot_eq_sum3]
        exact (mul_eq_zero.mp (by linear_combination hz)).resolve_left hfac_ne
      have : dot (x i ⨯₃ x j) (wθ θ) = -dot raw (wθ θ) := by
        rw [hraw_d]; simp [dot, dotProduct]
      exact hnz_m j hij (by linarith)
  -- Define ray m = (x i + ε_m • wθ θ) / √(1 + ε_m^2) ∈ S^2
  let εm : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  let ray : ℕ → X := fun m => (Real.sqrt (1 + εm m ^ 2))⁻¹ • (x i + εm m • wθ θ)
  have hεm_pos : ∀ m, 0 < εm m := fun m => by dsimp only [εm]; positivity
  have hray_sph : ∀ m, sphere (ray m) := fun m => by
    unfold sphere ray
    have hxi_s : dot (x i) (x i) = 1 := hx.1.1 i
    have hw_s : dot (wθ θ) (wθ θ) = 1 := hwθ_sph θ
    have ho : dot (wθ θ) (x i) = 0 := hwθ_orth θ
    have hsq : Real.sqrt (1 + εm m ^ 2) ^ 2 = 1 + εm m ^ 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (1 + εm m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [dot_eq_sum3] at hxi_s hw_s ho ⊢
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hpos.ne']
    linear_combination hxi_s + εm m ^ 2 * hw_s + 2 * εm m * ho - hsq
  have hεm_lim : Tendsto εm atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
      dsimp only [εm, Function.comp_apply]; push_cast; ring
  have hray_lim : Tendsto ray atTop (𝓝 (x i)) := by
    rw [tendsto_pi_nhds]; intro l
    have hsr : Tendsto (fun m : ℕ => (Real.sqrt (1 + εm m ^ 2))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => 1 + εm m ^ 2) atTop (𝓝 1) := by
        simpa using (hεm_lim.pow 2).const_add 1
      have := (Real.continuous_sqrt.tendsto 1).comp h1
      simpa using this.inv₀ (by positivity)
    have := hsr.mul ((hεm_lim.mul_const (wθ θ l)).const_add (x i l))
    simpa [ray, mul_add] using this
  -- Non-incident faces: witness z has dot z (x a) > 0 and dot z (x i) < dot z (x a)
  let nonInc := Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    face x t.1 t.2.1 t.2.2 ∧ i ≠ t.1 ∧ i ≠ t.2.1 ∧ i ≠ t.2.2
  have hev_avoid : ∀ t ∈ nonInc, ∀ᶠ m : ℕ in atTop, ¬RadialCell x t.1 t.2.1 t.2.2 (ray m) := by
    intro ⟨a, c, d⟩ ht
    have ⟨hf, hia, hic, hid⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨h1, h2, h3, z, hz, hj, hk, hlt⟩ := hf
    have hz_pos : 0 < dot z (x a) := by
      obtain ⟨r, hr_nn, hr_le, hza⟩ := (show ∃ r : ℝ, 0 ≤ r ∧ r ≤ Q / H n ∧ dot z (x a) = 1 - r ^ 2 / 2 from by
        have h1 : dot z (x a) = 1 - chord z (x a) ^ 2 / 2 := by
          linarith [chord_sq_sphere hz (hx.1.1 a)]
        obtain ⟨l, hl⟩ := hx.2.2 z hz
        have hle_l : dot z (x l) ≤ dot z (x a) := hlt l
        have hzl : dot z (x l) = 1 - chord z (x l) ^ 2 / 2 := by
          linarith [chord_sq_sphere hz (hx.1.1 l)]
        have hch_le : chord z (x a) ≤ Q / H n := by
          have hHpos : 0 < H n := H_pos (by omega)
          have hcl : chord z (x l) ≤ Q / H n := by
            rw [le_div_iff₀ hHpos]; linarith
          have hsq' : chord z (x a) ^ 2 ≤ chord z (x l) ^ 2 := by linarith
          nlinarith [chord_nonneg z (x a), chord_nonneg z (x l)]
        exact ⟨chord z (x a), chord_nonneg _ _, hch_le, h1⟩)
      have hHpos : 0 < H n := H_pos (by omega)
      have hr1 : r < 1 := lt_of_le_of_lt hr_le ((div_lt_one hHpos).mpr hQ)
      nlinarith
    have hlt_i : dot z (x i) < dot z (x a) := h4.strict h1 h2 h3 hz hj hk hlt i hia hic hid
    have hdot_cont : Continuous (fun w : X => dot z w) := by
      have : (fun w : X => dot z w) = fun w => z 0 * w 0 + z 1 * w 1 + z 2 * w 2 := by
        ext w; exact dot_eq_sum3 z w
      rw [this]
      exact ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))).add
        (continuous_const.mul (continuous_apply 2))
    filter_upwards [(hdot_cont.tendsto _ |>.comp hray_lim).eventually (isOpen_Iio.mem_nhds hlt_i)]
      with m hm hrc
    obtain ⟨_, α, β, γ, hα, hβ, hγ, hsum⟩ := hrc
    have hsum_ge : 1 ≤ α + β + γ := by
      have hc_le : dot (ray m) (ray m) ≤ α + β + γ := by
        have h1 : dot (ray m) (x a) ≤ 1 := (le_abs_self _).trans (abs_dot_le_one' (hray_sph m) (hx.1.1 a))
        have h2 : dot (ray m) (x c) ≤ 1 := (le_abs_self _).trans (abs_dot_le_one' (hray_sph m) (hx.1.1 c))
        have h3 : dot (ray m) (x d) ≤ 1 := (le_abs_self _).trans (abs_dot_le_one' (hray_sph m) (hx.1.1 d))
        have hlin : dot (ray m) (α • x a + β • x c + γ • x d) =
            α * dot (ray m) (x a) + β * dot (ray m) (x c) + γ * dot (ray m) (x d) := by
          rw [dot_eq_sum3]; simp [dot, Fin.sum_univ_three]; ring
        have heq_r : dot (ray m) (α • x a + β • x c + γ • x d) = dot (ray m) (ray m) := by
          rw [← hsum]
        nlinarith
      have hs := hray_sph m; unfold sphere at hs; linarith
    have hdz : dot z (ray m) = (α + β + γ) * dot z (x a) := by
      rw [hsum, dot_eq_sum3]
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj hk ⊢
      linear_combination -β * hj - γ * hk
    have hm' : dot z (ray m) < dot z (x a) := hm
    nlinarith
  -- Incident faces: coeff_i (ray m) > 0 for large m
  let inc := Finset.univ.filter fun p : Fin n × Fin n => face x i p.1 p.2
  have hev_inc : ∀ p ∈ inc, ∀ᶠ m : ℕ in atTop,
      0 < ((x p.1 ⨯₃ x p.2) ⬝ᵥ ray m) / D (x i) (x p.1) (x p.2) := by
    intro ⟨j, k⟩ hp
    have hf := (Finset.mem_filter.mp hp).2
    have hD := hf.det_ne hx hQ
    have hci : ((x j ⨯₃ x k) ⬝ᵥ x i) / D (x i) (x j) (x k) = 1 := by
      have : (x j ⨯₃ x k) ⬝ᵥ x i = D (x i) (x j) (x k) := by
        unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
      change ((x j ⨯₃ x k) ⬝ᵥ x i) / D (x i) (x j) (x k) = 1
      rw [this]; exact div_self hD
    have hcont : Continuous (fun w : X => ((x j ⨯₃ x k) ⬝ᵥ w) / D (x i) (x j) (x k)) := by
      have heq_f : (fun w : X => ((x j ⨯₃ x k) ⬝ᵥ w) / D (x i) (x j) (x k)) = fun w =>
          ((x j ⨯₃ x k) 0 * w 0 + (x j ⨯₃ x k) 1 * w 1 + (x j ⨯₃ x k) 2 * w 2) / D (x i) (x j) (x k) := by
        ext w; simp [dotProduct, Fin.sum_univ_three]
      rw [heq_f]
      exact (((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))).add
        (continuous_const.mul (continuous_apply 2))).div_const _
    exact (hcont.tendsto _ |>.comp hray_lim).eventually
      (isOpen_Ioi.mem_nhds (by linarith : (0 : ℝ) < ((x j ⨯₃ x k) ⬝ᵥ x i) / D (x i) (x j) (x k)))
  have hev_both := ((Filter.eventually_all_finset nonInc).mpr hev_avoid).and
    ((Filter.eventually_all_finset inc).mpr hev_inc)
  obtain ⟨m, hm_avoid, hm_inc⟩ := hev_both.exists
  -- Pick a face (i, j₀, k₀) covering ray m
  have hex0 : ∃ j₀ k₀ : Fin n, face x i j₀ k₀ ∧ RadialCell x i j₀ k₀ (ray m) := by
    obtain ⟨a, c, d, hf, hrc⟩ := radial_cover hx hn hQ h4 (ray m)
    obtain ⟨α, β, γ, hα, hβ, hγ, hs⟩ := hrc
    have hrc' : RadialCell x a c d (ray m) := ⟨hf, α, β, γ, hα, hβ, hγ, hs⟩
    by_cases hia : i = a
    · subst hia; exact ⟨c, d, hf, hrc'⟩
    · by_cases hic : i = c
      · subst hic
        exact ⟨d, a, hf.cycle, hf.cycle, β, γ, α, hβ, hγ, hα, by rw [hs]; ext l; simp; ring⟩
      · by_cases hid : i = d
        · subst hid
          exact ⟨a, c, hf.cycle.cycle, hf.cycle.cycle, γ, α, β, hγ, hα, hβ, by rw [hs]; ext l; simp; ring⟩
        · exact absurd hrc' (hm_avoid (a, c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hia, hic, hid⟩))
  obtain ⟨j₀, k₀, hf₀, hrc₀⟩ := hex0
  -- Coordinate scaling along ray m
  have hcoord_ray : ∀ {j k : Fin n} (hf : face x i j k),
      (((x k ⨯₃ x i) ⬝ᵥ ray m) / D (x i) (x j) (x k) =
        (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * (((x k ⨯₃ x i) ⬝ᵥ wθ θ) / D (x i) (x j) (x k))) ∧
      (((x i ⨯₃ x j) ⬝ᵥ ray m) / D (x i) (x j) (x k) =
        (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * (((x i ⨯₃ x j) ⬝ᵥ wθ θ) / D (x i) (x j) (x k))) := by
    intro j k hf
    have h0a : (x k ⨯₃ x i) ⬝ᵥ x i = 0 := by simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have h0b : (x i ⨯₃ x j) ⬝ᵥ x i = 0 := by simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
    constructor
    · have : (x k ⨯₃ x i) ⬝ᵥ ray m = (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * ((x k ⨯₃ x i) ⬝ᵥ wθ θ) := by
        unfold ray; simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0a ⊢
        linear_combination (Real.sqrt (1 + εm m ^ 2))⁻¹ * h0a
      rw [this, mul_div_assoc]
    · have : (x i ⨯₃ x j) ⬝ᵥ ray m = (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * ((x i ⨯₃ x j) ⬝ᵥ wθ θ) := by
        unfold ray; simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0b ⊢
        linear_combination (Real.sqrt (1 + εm m ^ 2))⁻¹ * h0b
      rw [this, mul_div_assoc]
  have hsc_pos : 0 < (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (hεm_pos m)
  have hDc_eq : ∀ {j k : Fin n}, D (x k) (x i) (x j) = D (x i) (x j) (x k) := by
    intro j k; unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
  have hiff_mem : ∀ {j k : Fin n} (hf : face x i j k),
      (θ ∈ wedge j k ↔ RadialInterior x i j k (ray m)) := by
    intro j k hf
    have hD := hf.det_ne hx hQ
    have ⟨hcr1, hcr2⟩ := hcoord_ray hf
    have hpos_i := hm_inc (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    constructor
    · rintro ⟨hw1, hw2⟩
      rw [hpos_sign k i j hf.cycle.cycle (wθ θ), hDc_eq] at hw1
      rw [hpos_sign i j k hf (wθ θ)] at hw2
      obtain ⟨α, β, γ, heq⟩ := cone_coordinates hD (ray m)
      have hbc := heq ▸ hbary (x i) (x j) (x k) α β γ hD
      refine ⟨hf, α, β, γ, hbc.1 ▸ hpos_i, ?_, ?_, heq⟩
      · rw [← hbc.2.1, hcr1]; exact mul_pos hsc_pos hw1
      · rw [← hbc.2.2, hcr2]; exact mul_pos hsc_pos hw2
    · rintro ⟨_, α, β, γ, _, hβ, hγ, heq⟩
      have hbc := heq ▸ hbary (x i) (x j) (x k) α β γ hD
      constructor
      · rw [hpos_sign k i j hf.cycle.cycle (wθ θ), hDc_eq]
        have : 0 < (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * (((x k ⨯₃ x i) ⬝ᵥ wθ θ) / D (x i) (x j) (x k)) := by
          rw [← hcr1, hbc.2.1]; exact hβ
        exact pos_of_mul_pos_right this hsc_pos.le
      · rw [hpos_sign i j k hf (wθ θ)]
        have : 0 < (Real.sqrt (1 + εm m ^ 2))⁻¹ * εm m * (((x i ⨯₃ x j) ⬝ᵥ wθ θ) / D (x i) (x j) (x k)) := by
          rw [← hcr2, hbc.2.2]; exact hγ
        exact pos_of_mul_pos_right this hsc_pos.le
  have hmem0 : θ ∈ wedge j₀ k₀ := by
    obtain ⟨_, α, β, γ, _, hβ, hγ, heq⟩ := hrc₀
    have hD0 := hf₀.det_ne hx hQ
    have hbc := heq ▸ hbary (x i) (x j₀) (x k₀) α β γ hD0
    have ⟨hcr1, hcr2⟩ := hcoord_ray hf₀
    have ⟨hne1, hne2⟩ := hnz_n hf₀
    constructor
    · refine lt_of_le_of_ne ?_ hne1.symm
      have hnn : 0 ≤ ((x k₀ ⨯₃ x i) ⬝ᵥ wθ θ) / D (x i) (x j₀) (x k₀) :=
        nonneg_of_mul_nonneg_right (by rw [← hcr1, hbc.2.1]; exact hβ) hsc_pos
      have hne_q := hne_sign k₀ i j₀ hf₀.cycle.cycle (wθ θ) hne1
      rw [hDc_eq] at hne_q
      exact ((hpos_sign k₀ i j₀ hf₀.cycle.cycle (wθ θ)).mpr (by rw [hDc_eq]; exact lt_of_le_of_ne hnn hne_q.symm)).le
    · refine lt_of_le_of_ne ?_ hne2.symm
      have hnn : 0 ≤ ((x i ⨯₃ x j₀) ⬝ᵥ wθ θ) / D (x i) (x j₀) (x k₀) :=
        nonneg_of_mul_nonneg_right (by rw [← hcr2, hbc.2.2]; exact hγ) hsc_pos
      have hne_q := hne_sign i j₀ k₀ hf₀ (wθ θ) hne2
      exact ((hpos_sign i j₀ k₀ hf₀ (wθ θ)).mpr (lt_of_le_of_ne hnn hne_q.symm)).le
  have hri0 : RadialInterior x i j₀ k₀ (ray m) := (hiff_mem hf₀).mp hmem0
  have hmem_swap : ∀ j k : Fin n, face x i j k → (θ ∈ wedge k j ↔ θ ∈ wedge j k) := by
    intro j k hf
    rw [hiff_mem hf.swap, hiff_mem hf]
    constructor
    · rintro ⟨_, α, β, γ, hα, hβ, hγ, he⟩
      exact ⟨hf, α, γ, β, hα, hγ, hβ, by rw [he]; ext l; simp; ring⟩
    · rintro ⟨_, α, β, γ, hα, hβ, hγ, he⟩
      exact ⟨hf.swap, α, γ, β, hα, hγ, hβ, by rw [he]; ext l; simp; ring⟩
  have huniq_w : ∀ j k : Fin n, face x i j k → θ ∈ wedge j k →
      (j, k) = (j₀, k₀) ∨ (j, k) = (k₀, j₀) := by
    intro j k hf htw
    have hri := (hiff_mem hf).mp htw
    have hrc : RadialCell x i j k (ray m) :=
      let ⟨hf', α, β, γ, hα, hβ, hγ, he⟩ := hri; ⟨hf', α, β, γ, hα.le, hβ.le, hγ.le, he⟩
    have heq := RadialInterior.unique hri0 hrc hx hQ h4
    have hj_m : j ∈ ({i, j₀, k₀} : Finset (Fin n)) := (Finset.ext_iff.mp heq j).mpr (by simp)
    have hk_m : k ∈ ({i, j₀, k₀} : Finset (Fin n)) := (Finset.ext_iff.mp heq k).mpr (by simp)
    have h12 : i ≠ j := hf.1; have h13 : i ≠ k := hf.2.1; have h23 : j ≠ k := hf.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_m hk_m
    rcases hj_m with rfl | rfl | rfl <;> rcases hk_m with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
      | exact Or.inl rfl | exact Or.inr rfl
  have hpair_ne : (j₀, k₀) ≠ (k₀, j₀) := fun h => hf₀.2.2.1 (congrArg Prod.fst h)
  have hsum_eq : (∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0) =
      ({(j₀, k₀), (k₀, j₀)} : Finset (Fin n × Fin n)).card := by
    calc _ = ∑ p : Fin n × Fin n, if face x i p.1 p.2 ∧ θ ∈ wedge p.1 p.2 then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            by_cases h1 : face x i j k <;> by_cases h2 : θ ∈ wedge j k <;> simp [h1, h2]
      _ = ∑ p : Fin n × Fin n, if p ∈ ({(j₀, k₀), (k₀, j₀)} : Finset (Fin n × Fin n)) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun ⟨j, k⟩ _ => by
            have hiff : (face x i j k ∧ θ ∈ wedge j k) ↔
                (j, k) ∈ ({(j₀, k₀), (k₀, j₀)} : Finset (Fin n × Fin n)) := by
              rw [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hf, hw⟩ => huniq_w j k hf hw, fun he => he.elim
                (fun h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hf₀, hmem0⟩)
                (fun h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hf₀.swap, (hmem_swap _ _ hf₀).mpr hmem0⟩)⟩
            exact if_congr hiff rfl rfl
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq, Finset.card_pair hpair_ne]; norm_num

/-- Summary of spherical areas, vertex angles, face count, and edge count for a Delaunay triangulation. -/
lemma delaunay_face_summary {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (s2Prob (faceTriSet x i j k)).toReal else 0) = 6 ∧
    (∀ i : Fin n, (∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then faceAngle x i j k else 0) = 4 * Real.pi) ∧
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) = 12 * (n : ℝ) - 24 ∧
    (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) = 6 * (n : ℝ) - 12 := by
  let normalOf : Fin n → Fin n → Fin n → X := faceNormal x
  have hnorm_spec : ∀ {i j k : Fin n}, face x i j k →
      sphere (normalOf i j k) ∧ dot (normalOf i j k) (x i) = 0 ∧
      dot (normalOf i j k) (x j) = 0 ∧ 0 < dot (normalOf i j k) (x k) :=
    fun hf => faceNormal_spec hx hQ hf
  have hnorm_abs_lt : ∀ {i j k : Fin n}, face x i j k →
      |dot (normalOf j k i) (normalOf k i j)| < 1 := by
    intro i j k hf
    have h1 := hnorm_spec hf.cycle
    have h2 := hnorm_spec hf.cycle.cycle
    have hle : |dot (normalOf j k i) (normalOf k i j)| ≤ 1 := abs_dot_le_one' h1.1 h2.1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hpar : normalOf j k i = (dot (normalOf j k i) (normalOf k i j)) • normalOf k i j := by
      set a := normalOf j k i
      set c := normalOf k i j
      set d := dot a c
      have hsq : dot (a - d • c) (a - d • c) = 0 := by
        have hs1 : dot a a = 1 := h1.1
        have hs2 : dot c c = 1 := h2.1
        have hd_def : dot a c = d := rfl
        have hd2 : d ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
        rw [dot_eq_sum3] at hs1 hs2 hd_def ⊢
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination hs1 - 2 * d * hd_def + d ^ 2 * hs2 - hd2
      ext l
      have hsum0 : ∑ m : Fin 3, (a m - d * c m) ^ 2 = 0 := by
        rw [Fin.sum_univ_three]
        rw [dot_eq_sum3] at hsq; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsq
        nlinarith [hsq]
      have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg (a m - d * c m))).mp hsum0 l (Finset.mem_univ l)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
    have hd := congrArg (fun u => dot u (x i)) hpar
    have hr : dot ((dot (normalOf j k i) (normalOf k i j)) • normalOf k i j) (x i) = 0 := by
      have hz := h2.2.2.1; rw [dot_eq_sum3] at hz ⊢; simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination dot (normalOf j k i) (normalOf k i j) * hz
    rw [hr] at hd; linarith [h1.2.2.2]
  let triSet : Fin n → Fin n → Fin n → Set X := fun i j k =>
    {w : X | 0 < dot (normalOf j k i) w ∧ 0 < dot (normalOf k i j) w ∧ 0 < dot (normalOf i j k) w}
  let ang : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    Real.pi - Real.arccos (dot (normalOf k i j) (normalOf i j k))
  -- Step 1: Each ordered face satisfies Girard's formula
  have hgirard : ∀ i j k : Fin n, face x i j k →
      4 * Real.pi * (s2Prob (triSet i j k)).toReal = ang i j k + ang j k i + ang k i j - Real.pi := by
    intro i j k hf
    have h1 := s2Prob_spherical_tri (hnorm_spec hf.cycle).1 (hnorm_spec hf.cycle.cycle).1
      (hnorm_spec hf).1 (hnorm_abs_lt hf) (hnorm_abs_lt hf.cycle) (hnorm_abs_lt hf.cycle.cycle)
    dsimp only [triSet, ang]; linarith
  -- Step 2: Every unit vector outside finitely many great circles belongs to exactly 6 ordered faces!
  have hsum_area : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (s2Prob (triSet i j k)).toReal else 0) = 6 := by
    let badE : Set X := ⋃ (p : Fin n × Fin n),
      if x p.1 ⨯₃ x p.2 = 0 then ∅ else {w : X | dot (x p.1 ⨯₃ x p.2) w = 0}
    have hbadE_zero : s2Prob badE = 0 := by
      refine measure_iUnion_null fun ⟨a, c⟩ => ?_
      split_ifs with h0
      · simp
      · let u := (chord (x a ⨯₃ x c) 0)⁻¹ • (x a ⨯₃ x c)
        have hp : 0 < chord (x a ⨯₃ x c) 0 := chord_pos_of_ne h0
        have hu : sphere u := by
          have hsq : dot (x a ⨯₃ x c) (x a ⨯₃ x c) = chord (x a ⨯₃ x c) 0 ^ 2 := by
            rw [chord_sq]; simp [dot, dotProduct]
          unfold sphere u; simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at hsq ⊢
          field_simp [hp.ne']; linarith
        have heq : {w : X | dot (x a ⨯₃ x c) w = 0} = {w : X | dot u w = 0} := by
          ext w; simp only [u, mem_ofPred_eq, dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
          constructor <;> intro hz <;> nlinarith [inv_pos.mpr hp]
        rw [heq]; exact s2Prob_great_circle_zero hu
    -- For w ∈ S^2 \ badE, w lies in a UNIQUE unordered face hence EXACTLY 6 ordered faces!
    have hiff_rad : ∀ {i j k : Fin n} (hf : face x i j k) {w : X},
        (w ∈ triSet i j k) ↔ (0 < ((x j ⨯₃ x k) ⬝ᵥ w) / D (x i) (x j) (x k) ∧
          0 < ((x k ⨯₃ x i) ⬝ᵥ w) / D (x i) (x j) (x k) ∧
          0 < ((x i ⨯₃ x j) ⬝ᵥ w) / D (x i) (x j) (x k)) := by
      intro i j k hf w
      have hD : D (x i) (x j) (x k) ≠ 0 := hf.det_ne hx hQ
      have hpos_sign : ∀ a c d : Fin n, face x a c d →
          ∀ u : X, 0 < dot (normalOf a c d) u ↔ 0 < ((x a ⨯₃ x c) ⬝ᵥ u) / D (x a) (x c) (x d) := by
        intro a c d hfa u
        have hDa := hfa.det_ne hx hQ
        let raw := (x c - x a) ⨯₃ (x a)
        have hraw : raw = x c ⨯₃ x a := by ext l; fin_cases l <;> simp [raw, cross_apply] <;> ring
        have hraw_d : dot raw u = -((x a ⨯₃ x c) ⬝ᵥ u) := by
          rw [hraw]; simp [dot, dotProduct, Fin.sum_univ_three, cross_apply]; ring
        have hraw_k : dot raw (x d) = -D (x a) (x c) (x d) := by
          rw [hraw]; unfold D dot; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
        have hDaD : D (x a) (x c) (x d) ≠ 0 := hDa
        have hlen : 0 < chord raw 0 := chord_pos_of_ne (fun h0 => by
          have hz : dot raw (x d) = 0 := by simp [h0, dot]
          exact hDaD (by linarith [hraw_k, hz]))
        set sg : ℝ := if 0 < dot raw (x d) then 1 else -1
        have hnf : dot (normalOf a c d) u = (chord raw 0)⁻¹ * (-sg * D (x a) (x c) (x d)) *
            (((x a ⨯₃ x c) ⬝ᵥ u) / D (x a) (x c) (x d)) := by
          have h1 : dot (normalOf a c d) u = (chord raw 0)⁻¹ * sg * dot raw u := by
            change dot ((chord raw 0)⁻¹ • (sg • raw)) u = _
            rw [dot_eq_sum3, dot_eq_sum3]; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, hraw_d]
          calc (chord raw 0)⁻¹ * sg * -((x a ⨯₃ x c) ⬝ᵥ u)
              = (chord raw 0)⁻¹ * (-sg) * ((x a ⨯₃ x c) ⬝ᵥ u) := by ring
            _ = (chord raw 0)⁻¹ * (-sg) * (D (x a) (x c) (x d) * (((x a ⨯₃ x c) ⬝ᵥ u) / D (x a) (x c) (x d))) := by
                rw [mul_div_cancel₀ _ hDaD]
            _ = _ := by ring
        have hfac : 0 < (chord raw 0)⁻¹ * (-sg * D (x a) (x c) (x d)) := by
          dsimp only [sg]; split_ifs with h
          · rw [hraw_k] at h; exact mul_pos (inv_pos.mpr hlen) (by linarith)
          · have hlt : dot raw (x d) < 0 := lt_of_le_of_ne (le_of_not_gt h) (by rw [hraw_k]; exact neg_ne_zero.mpr hDaD)
            rw [hraw_k] at hlt; exact mul_pos (inv_pos.mpr hlen) (by linarith)
        rw [hnf]; exact mul_pos_iff_of_pos_left hfac
      change (0 < dot (normalOf j k i) w ∧ 0 < dot (normalOf k i j) w ∧ 0 < dot (normalOf i j k) w) ↔ _
      rw [hpos_sign j k i hf.cycle w, hpos_sign k i j hf.cycle.cycle w, hpos_sign i j k hf w]
      have hDc1 : D (x j) (x k) (x i) = D (x i) (x j) (x k) := by unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
      have hDc2 : D (x k) (x i) (x j) = D (x i) (x j) (x k) := by unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
      rw [hDc1, hDc2]
    have hbary : ∀ (u v r : X) (a c d : ℝ), D u v r ≠ 0 →
        ((v ⨯₃ r) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = a ∧
        ((r ⨯₃ u) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = c ∧
        ((u ⨯₃ v) ⬝ᵥ (a • u + c • v + d • r)) / D u v r = d := by
      intro u v r a c d hD'
      have h1 : (v ⨯₃ r) ⬝ᵥ (a • u + c • v + d • r) = a * D u v r := by
        unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : (r ⨯₃ u) ⬝ᵥ (a • u + c • v + d • r) = c * D u v r := by
        unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h3 : (u ⨯₃ v) ⬝ᵥ (a • u + c • v + d • r) = d * D u v r := by
        unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨by rw [h1, mul_div_cancel_right₀ _ hD'], by rw [h2, mul_div_cancel_right₀ _ hD'],
        by rw [h3, mul_div_cancel_right₀ _ hD']⟩
    have hpw6 : ∀ᵐ w ∂s2Prob,
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if face x i j k then (triSet i j k).indicator (fun _ => (1 : ℝ)) w else 0) = 6 := by
      have hnb_ae : ∀ᵐ w ∂s2Prob, w ∉ badE := by rw [ae_iff]; simpa using hbadE_zero
      filter_upwards [s2Prob_ae_sphere, hnb_ae] with w hw hnb
      obtain ⟨i₀, j₀, k₀, hf₀, hrc₀⟩ := radial_cover hx hn hQ h4 w
      have hmem₀ : w ∈ triSet i₀ j₀ k₀ := by
        rw [hiff_rad hf₀]
        obtain ⟨a, c, d, ha, hc, hd, heqw⟩ := hrc₀
        have hD := hf₀.det_ne hx hQ
        have hcoord := heqw ▸ hbary (x i₀) (x j₀) (x k₀) a c d hD
        rw [hcoord.1, hcoord.2.1, hcoord.2.2]
        have hnz : ∀ p q : Fin n, x p ⨯₃ x q ≠ 0 → dot (x p ⨯₃ x q) w ≠ 0 := fun p q hne hz =>
          hnb (Set.mem_iUnion.mpr ⟨(p, q), by simpa [hne] using hz⟩)
        refine ⟨lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hc fun h0 => ?_, lt_of_le_of_ne hd fun h0 => ?_⟩
        · have hne_jk : x j₀ ⨯₃ x k₀ ≠ 0 := fun hz => hD (by
            have hc' : (x i₀ ⨯₃ x j₀) ⬝ᵥ x k₀ = (x j₀ ⨯₃ x k₀) ⬝ᵥ x i₀ := by
              simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
            rw [hc', hz, zero_dotProduct])
          exact hnz j₀ k₀ hne_jk (by have h := hcoord.1; rw [← h0, div_eq_zero_iff] at h; exact h.resolve_right hD)
        · have hne_ki : x k₀ ⨯₃ x i₀ ≠ 0 := fun hz => hD (by
            have hc' : (x i₀ ⨯₃ x j₀) ⬝ᵥ x k₀ = (x k₀ ⨯₃ x i₀) ⬝ᵥ x j₀ := by
              simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
            rw [hc', hz, zero_dotProduct])
          exact hnz k₀ i₀ hne_ki (by have h := hcoord.2.1; rw [← h0, div_eq_zero_iff] at h; exact h.resolve_right hD)
        · have hne_ij : x i₀ ⨯₃ x j₀ ≠ 0 := fun hz => hD (by rw [hz, zero_dotProduct])
          exact hnz i₀ j₀ hne_ij (by have h := hcoord.2.2; rw [← h0, div_eq_zero_iff] at h; exact h.resolve_right hD)
      let perm6 : Finset (Fin n × Fin n × Fin n) :=
        {(i₀, j₀, k₀), (i₀, k₀, j₀), (j₀, k₀, i₀), (j₀, i₀, k₀), (k₀, i₀, j₀), (k₀, j₀, i₀)}
      have hcard6 : perm6.card = 6 := by
        have h12 := hf₀.1; have h13 := hf₀.2.1; have h23 := hf₀.2.2.1
        simp [perm6, h12, h13, h23, h12.symm, h13.symm, h23.symm]
      have hmem_iff : ∀ p : Fin n × Fin n × Fin n,
          (face x p.1 p.2.1 p.2.2 ∧ w ∈ triSet p.1 p.2.1 p.2.2) ↔ p ∈ perm6 := by
        intro ⟨i, j, k⟩
        constructor
        · rintro ⟨hf, hwt⟩
          have hri : RadialInterior x i j k w := by
            rw [hiff_rad hf] at hwt
            have hD := hf.det_ne hx hQ
            obtain ⟨a, c, d, heqw⟩ := cone_coordinates hD w
            have hcoords := heqw ▸ hbary (x i) (x j) (x k) a c d hD
            exact ⟨hf, a, c, d, hcoords.1 ▸ hwt.1, hcoords.2.1 ▸ hwt.2.1, hcoords.2.2 ▸ hwt.2.2, heqw⟩
          have hri0 : RadialInterior x i₀ j₀ k₀ w := by
            rw [hiff_rad hf₀] at hmem₀
            have hD0 := hf₀.det_ne hx hQ
            obtain ⟨a, c, d, heqw⟩ := cone_coordinates hD0 w
            have hcoords := heqw ▸ hbary (x i₀) (x j₀) (x k₀) a c d hD0
            exact ⟨hf₀, a, c, d, hcoords.1 ▸ hmem₀.1, hcoords.2.1 ▸ hmem₀.2.1, hcoords.2.2 ▸ hmem₀.2.2, heqw⟩
          have hrc : RadialCell x i j k w :=
            let ⟨hf', a, c, d, ha, hc, hd, he⟩ := hri; ⟨hf', a, c, d, ha.le, hc.le, hd.le, he⟩
          have heq := RadialInterior.unique hri0 hrc hx hQ h4
          have hi_m : i ∈ ({i₀, j₀, k₀} : Finset (Fin n)) := by
            have := heq; rw [Finset.ext_iff] at this; exact (this i).mpr (by simp)
          have hj_m : j ∈ ({i₀, j₀, k₀} : Finset (Fin n)) := by
            have := heq; rw [Finset.ext_iff] at this; exact (this j).mpr (by simp)
          have hk_m : k ∈ ({i₀, j₀, k₀} : Finset (Fin n)) := by
            have := heq; rw [Finset.ext_iff] at this; exact (this k).mpr (by simp)
          have h12 : i ≠ j := hf.1
          have h13 : i ≠ k := hf.2.1
          have h23 : j ≠ k := hf.2.2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_m hj_m hk_m
          simp only [perm6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases hi_m with rfl | rfl | rfl <;> rcases hj_m with rfl | rfl | rfl <;>
          rcases hk_m with rfl | rfl | rfl
          all_goals
            first
            | exact absurd rfl h12
            | exact absurd rfl h13
            | exact absurd rfl h23
            | exact Or.inl ⟨rfl, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
        · intro hp
          simp only [perm6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
          have hsym : ∀ {a c d : Fin n}, face x a c d → w ∈ triSet a c d →
              (w ∈ triSet a d c ∧ w ∈ triSet c d a) := by
            intro a c d hfa hw'
            have hD := hfa.det_ne hx hQ
            rw [hiff_rad hfa] at hw'
            refine ⟨?_, ?_⟩
            · rw [hiff_rad hfa.swap]
              have hDs : D (x a) (x d) (x c) = -D (x a) (x c) (x d) := by unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
              rw [hDs]
              have c1 : (x d ⨯₃ x c) ⬝ᵥ w = -((x c ⨯₃ x d) ⬝ᵥ w) := by simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
              have c2 : (x c ⨯₃ x a) ⬝ᵥ w = -((x a ⨯₃ x c) ⬝ᵥ w) := by simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
              have c3 : (x a ⨯₃ x d) ⬝ᵥ w = -((x d ⨯₃ x a) ⬝ᵥ w) := by simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
              rw [c1, c2, c3, neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]
              exact ⟨hw'.1, hw'.2.2, hw'.2.1⟩
            · rw [hiff_rad hfa.cycle]
              have hDc : D (x c) (x d) (x a) = D (x a) (x c) (x d) := by unfold D; simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
              rw [hDc]; exact ⟨hw'.2.1, hw'.2.2, hw'.1⟩
          rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨hf₀, hmem₀⟩
          · exact ⟨hf₀.swap, (hsym hf₀ hmem₀).1⟩
          · exact ⟨hf₀.cycle, (hsym hf₀ hmem₀).2⟩
          · exact ⟨hf₀.swap.cycle.cycle, (hsym hf₀.swap.cycle (hsym hf₀.swap (hsym hf₀ hmem₀).1).2).2⟩
          · exact ⟨hf₀.cycle.cycle, (hsym hf₀.cycle (hsym hf₀ hmem₀).2).2⟩
          · exact ⟨hf₀.swap.cycle, (hsym hf₀.swap (hsym hf₀ hmem₀).1).2⟩
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if face x i j k then (triSet i j k).indicator (fun _ => (1 : ℝ)) w else 0) =
          (perm6.card : ℝ) := by
        calc _ = ∑ p : Fin n × Fin n × Fin n,
              if face x p.1 p.2.1 p.2.2 ∧ w ∈ triSet p.1 p.2.1 p.2.2 then (1 : ℝ) else 0 := by
              rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => by
                by_cases h1 : face x i j k <;> by_cases h2 : w ∈ triSet i j k <;> simp [h1, h2]
          _ = ∑ p : Fin n × Fin n × Fin n, if p ∈ perm6 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun p _ => by simp [hmem_iff p]
          _ = (perm6.card : ℝ) := by simp
      rw [hsum_eq, hcard6]; norm_num
    have := isProbabilityMeasure_s2Prob
    have hTm : ∀ i j k : Fin n, MeasurableSet (triSet i j k) := fun i j k =>
      (measurableSet_dot_pos (normalOf j k i)).inter
        ((measurableSet_dot_pos (normalOf k i j)).inter (measurableSet_dot_pos (normalOf i j k)))
    have hint := integral_congr_ae hpw6
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint
    have hi_int : ∀ (s : Finset (Fin n)) (f : Fin n → X → ℝ),
        (∀ a ∈ s, Integrable (f a) s2Prob) → Integrable (fun w => ∑ a ∈ s, f a w) s2Prob := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hsum := (hf a (Finset.mem_insert_self a s)).add (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))
        exact hsum.congr (ae_of_all _ fun w => (Finset.sum_insert ha).symm)
    have hi_sum : ∀ (s : Finset (Fin n)) (f : Fin n → X → ℝ),
        (∀ a ∈ s, Integrable (f a) s2Prob) →
        ∫ w, (∑ a ∈ s, f a w) ∂s2Prob = ∑ a ∈ s, ∫ w, f a w ∂s2Prob := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha1 := integral_add (hf a (Finset.mem_insert_self a s))
          (hi_int s f fun c hc => hf c (Finset.mem_insert_of_mem hc))
        simp_rw [Finset.sum_insert ha]; rw [ha1, ih fun c hc => hf c (Finset.mem_insert_of_mem hc)]
    rw [hi_sum Finset.univ _ fun i _ => hi_int Finset.univ _ fun j _ =>
      hi_int Finset.univ _ fun k _ => by
        split_ifs
        · exact (integrable_const (1 : ℝ)).indicator (hTm i j k)
        · exact integrable_zero _ _ _] at hint
    have hrw : ∀ i j k : Fin n,
        ∫ w, (if face x i j k then (triSet i j k).indicator (fun _ => (1 : ℝ)) w else 0) ∂s2Prob =
          if face x i j k then (s2Prob (triSet i j k)).toReal else 0 := by
      intro i j k; split_ifs
      · change ∫ w, (triSet i j k).indicator 1 w ∂s2Prob = _
        rw [integral_indicator_one (hTm i j k), Measure.real]
      · simp
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if face x i j k then (s2Prob (triSet i j k)).toReal else 0)
        = ∑ i : Fin n, ∫ w, ∑ j : Fin n, ∑ k : Fin n,
            (if face x i j k then (triSet i j k).indicator (fun _ => (1 : ℝ)) w else 0) ∂s2Prob := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hi_sum Finset.univ _ fun j _ => hi_int Finset.univ _ fun k _ => by
            split_ifs
            · exact (integrable_const (1 : ℝ)).indicator (hTm i j k)
            · exact integrable_zero _ _ _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hi_sum Finset.univ _ fun k _ => by
            split_ifs
            · exact (integrable_const (1 : ℝ)).indicator (hTm i j k)
            · exact integrable_zero _ _ _]
          exact Finset.sum_congr rfl fun k _ => (hrw i j k).symm
      _ = 6 := hint
  -- Step 4: For each vertex i, ∑_{j,k : face x i j k} ang i j k = 4π
  have hsum_ang : ∀ i : Fin n, (∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then ang i j k else 0) = 4 * Real.pi := by
    intro i
    obtain ⟨U, hU⟩ := exists_orth_map (hx.1.1 i)
    let u1 : X := ofE3 (U (toE3 ![1, 0, 0]))
    let u2 : X := ofE3 (U (toE3 ![0, 1, 0]))
    let wθ : ℝ → X := fun θ => Real.cos θ • u1 + Real.sin θ • u2
    have hdot_orth : ∀ a c : X, dot (ofE3 (U (toE3 a))) (ofE3 (U (toE3 c))) = dot a c := by
      intro a c; rw [← inner_toE3, toE3_ofE3, toE3_ofE3, U.inner_map_map, inner_toE3]
    have hxi : x i = ofE3 (U (toE3 ![0, 0, 1])) := by
      have : e3 = ![0, 0, 1] := rfl; rw [← this, ← e3E, hU, ofE3_toE3]
    have hu1s : sphere u1 := by rw [sphere, hdot_orth]; simp [dot, Fin.sum_univ_three]
    have hu2s : sphere u2 := by rw [sphere, hdot_orth]; simp [dot, Fin.sum_univ_three]
    have h12o : dot u1 u2 = 0 := by rw [hdot_orth]; simp [dot, Fin.sum_univ_three]
    have h1io : dot u1 (x i) = 0 := by rw [hxi, hdot_orth]; simp [dot, Fin.sum_univ_three]
    have h2io : dot u2 (x i) = 0 := by rw [hxi, hdot_orth]; simp [dot, Fin.sum_univ_three]
    have hwθ_sph : ∀ θ, sphere (wθ θ) := fun θ => by
      unfold sphere wθ
      have hcs := Real.cos_sq_add_sin_sq θ
      simp only [sphere, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu1s hu2s h12o ⊢
      linear_combination Real.cos θ ^ 2 * hu1s + Real.sin θ ^ 2 * hu2s + 2 * Real.cos θ * Real.sin θ * h12o + hcs
    have hwθ_orth : ∀ θ, dot (wθ θ) (x i) = 0 := fun θ => by
      unfold wθ; simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1io h2io ⊢
      linear_combination Real.cos θ * h1io + Real.sin θ * h2io
    -- For any unit vector v ⊥ x i, the 1D measure of {θ ∈ (-π, π) : 0 < v·wθ} = π;
    -- for two non-parallel unit vectors v₁, v₂ ⊥ x i, measure of {θ : 0 < v₁·wθ ∧ 0 < v₂·wθ} = π - arccos(v₁·v₂)!
    have hwedge : ∀ {v1 v2 : X}, sphere v1 → sphere v2 →
        dot v1 (x i) = 0 → dot v2 (x i) = 0 → |dot v1 v2| < 1 →
        ∫ θ in Ioo (-Real.pi) Real.pi,
          ({θ : ℝ | 0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ)}.indicator (fun _ => (1 : ℝ)) θ) =
          Real.pi - Real.arccos (dot v1 v2) := by
      intro v1 v2 hv1 hv2 ho1 ho2 habs
      -- Write v1, v2 in orthonormal basis (u1, u2) of (x i)⊥
      have hrep : ∀ v : X, dot v (x i) = 0 →
          v = (dot v u1) • u1 + (dot v u2) • u2 := by
        intro v ho
        let a := U.symm (toE3 v)
        have ha2 : a 2 = 0 := by
          have h1 : inner ℝ (toE3 ![0, 0, 1]) a = dot (x i) v := by
            rw [hxi, ← inner_toE3, toE3_ofE3, ← U.inner_map_map (toE3 ![0, 0, 1]) a]
            simp [a]
          have h0 : dot (x i) v = 0 := by rw [show dot (x i) v = dot v (x i) by simp [dot, mul_comm]]; exact ho
          rw [h0, ← toE3_ofE3 a, inner_toE3] at h1
          simpa [dot, Fin.sum_univ_three, ofE3] using h1
        have ha0 : a 0 = dot v u1 := by
          have h1 : inner ℝ (toE3 ![1, 0, 0]) a = dot u1 v := by
            rw [← inner_toE3, toE3_ofE3, ← U.inner_map_map (toE3 ![1, 0, 0]) a]; simp [a]
          rw [show dot u1 v = dot v u1 by simp [dot, mul_comm], ← toE3_ofE3 a, inner_toE3] at h1
          simpa [dot, Fin.sum_univ_three, ofE3] using h1
        have ha1 : a 1 = dot v u2 := by
          have h1 : inner ℝ (toE3 ![0, 1, 0]) a = dot u2 v := by
            rw [← inner_toE3, toE3_ofE3, ← U.inner_map_map (toE3 ![0, 1, 0]) a]; simp [a]
          rw [show dot u2 v = dot v u2 by simp [dot, mul_comm], ← toE3_ofE3 a, inner_toE3] at h1
          simpa [dot, Fin.sum_univ_three, ofE3] using h1
        have ha_eq : a = a 0 • toE3 ![1, 0, 0] + a 1 • toE3 ![0, 1, 0] := by
          ext l; fin_cases l <;> simp [toE3, ha2]
        have h1 := congrArg (fun e => ofE3 (U e)) ha_eq
        simp only [a, map_add, map_smul, ha0, ha1] at h1
        rw [U.apply_symm_apply, ofE3_toE3] at h1
        exact h1
      have hlin_dot : ∀ (a1 a2 c1 c2 : ℝ),
          dot (a1 • u1 + a2 • u2) (c1 • u1 + c2 • u2) = a1 * c1 + a2 * c2 := by
        intro a1 a2 c1 c2
        have s1 : dot u1 u1 = 1 := hu1s
        have s2 : dot u2 u2 = 1 := hu2s
        have s12 : dot u1 u2 = 0 := h12o
        simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at s1 s2 s12 ⊢
        linear_combination (a1 * c1) * s1 + (a2 * c2) * s2 + (a1 * c2 + a2 * c1) * s12
      have hdot_v : ∀ v : X, dot v (x i) = 0 → ∀ θ,
          dot v (wθ θ) = dot v u1 * Real.cos θ + dot v u2 * Real.sin θ := by
        intro v ho θ
        calc dot v (wθ θ) = dot (dot v u1 • u1 + dot v u2 • u2) (Real.cos θ • u1 + Real.sin θ • u2) := by
              rw [← hrep v ho]
          _ = dot v u1 * Real.cos θ + dot v u2 * Real.sin θ := hlin_dot _ _ _ _
      let z1 : ℂ := ⟨dot v1 u1, dot v1 u2⟩
      let z2 : ℂ := ⟨dot v2 u1, dot v2 u2⟩
      have hnorm_pair : ∀ v : X, sphere v → dot v (x i) = 0 →
          ‖(⟨dot v u1, dot v u2⟩ : ℂ)‖ = 1 := by
        intro v hv ho
        have hsq : dot v u1 ^ 2 + dot v u2 ^ 2 = 1 := by
          have hv' : dot v v = 1 := hv
          calc dot v u1 ^ 2 + dot v u2 ^ 2
              = dot v u1 * dot v u1 + dot v u2 * dot v u2 := by ring
            _ = dot (dot v u1 • u1 + dot v u2 • u2) (dot v u1 • u1 + dot v u2 • u2) := (hlin_dot _ _ _ _).symm
            _ = dot v v := by rw [← hrep v ho]
            _ = 1 := hv'
        rw [Complex.norm_def, Complex.normSq_apply]; simp only [sq] at hsq; rw [hsq, Real.sqrt_one]
      have hnorm1 : ‖z1‖ = 1 := hnorm_pair v1 hv1 ho1
      have hnorm2 : ‖z2‖ = 1 := hnorm_pair v2 hv2 ho2
      let φ1 := Complex.arg z1; let φ2 := Complex.arg z2
      have hdot_trig : ∀ v : X, (z : ℂ) → z = ⟨dot v u1, dot v u2⟩ → ‖z‖ = 1 →
          dot v (x i) = 0 → ∀ θ, dot v (wθ θ) = Real.cos (θ - Complex.arg z) := by
        intro v z hz hzn ho θ
        subst hz
        rw [hdot_v v ho θ, Real.cos_sub]
        have hc := Complex.norm_mul_cos_arg (⟨dot v u1, dot v u2⟩ : ℂ)
        have hs := Complex.norm_mul_sin_arg (⟨dot v u1, dot v u2⟩ : ℂ)
        rw [hzn, one_mul] at hc hs
        change Real.cos (Complex.arg (⟨dot v u1, dot v u2⟩ : ℂ)) = dot v u1 at hc
        change Real.sin (Complex.arg (⟨dot v u1, dot v u2⟩ : ℂ)) = dot v u2 at hs
        rw [hc, hs]; ring
      -- Rotate θ by φ1 and map mod 2π to reduce to vol_angle_wedge!
      have hcos_d : Real.cos (φ2 - φ1) = dot v1 v2 := by
        rw [Real.cos_sub]
        have c1 : Real.cos φ1 = dot v1 u1 := by
          have := Complex.norm_mul_cos_arg z1; rw [hnorm1, one_mul] at this; exact this
        have s1 : Real.sin φ1 = dot v1 u2 := by
          have := Complex.norm_mul_sin_arg z1; rw [hnorm1, one_mul] at this; exact this
        have c2 : Real.cos φ2 = dot v2 u1 := by
          have := Complex.norm_mul_cos_arg z2; rw [hnorm2, one_mul] at this; exact this
        have s2 : Real.sin φ2 = dot v2 u2 := by
          have := Complex.norm_mul_sin_arg z2; rw [hnorm2, one_mul] at this; exact this
        have h12 : dot v1 v2 = dot v1 u1 * dot v2 u1 + dot v1 u2 * dot v2 u2 := by
          calc dot v1 v2 = dot (dot v1 u1 • u1 + dot v1 u2 • u2) (dot v2 u1 • u1 + dot v2 u2 • u2) := by
                rw [← hrep v1 ho1, ← hrep v2 ho2]
            _ = _ := hlin_dot _ _ _ _
        rw [h12, c1, s1, c2, s2]; ring
      have hrew_all : ∀ θ : ℝ,
          {θ : ℝ | 0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ)}.indicator (fun _ => (1 : ℝ)) θ =
          {θ : ℝ | 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)}.indicator (fun _ => (1 : ℝ)) θ := by
        intro θ
        have h1' : dot v1 (wθ θ) = Real.cos (θ - φ1) := hdot_trig v1 z1 rfl hnorm1 ho1 θ
        have h2' : dot v2 (wθ θ) = Real.cos (θ - φ2) := hdot_trig v2 z2 rfl hnorm2 ho2 θ
        by_cases hm : 0 < Real.cos (θ - φ1) ∧ 0 < Real.cos (θ - φ2)
        · have hm' : θ ∈ {θ : ℝ | 0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ)} := by
            change 0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ); rwa [h1', h2']
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
        · have hm' : θ ∉ {θ : ℝ | 0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ)} := by
            change ¬(0 < dot v1 (wθ θ) ∧ 0 < dot v2 (wθ θ)); rwa [h1', h2']
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
      simp_rw [hrew_all]
      have habs' : |Real.cos (φ2 - φ1)| < 1 := by rwa [hcos_d]
      rw [integral_cos_wedge_shift φ1 φ2 habs', hcos_d]
    let wedge : Fin n → Fin n → Set ℝ := fun j k =>
      {θ : ℝ | 0 < dot (normalOf k i j) (wθ θ) ∧ 0 < dot (normalOf i j k) (wθ θ)}
    have hpw2 : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
        (∑ j : Fin n, ∑ k : Fin n,
          if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0) = 2 :=
      wedge_sum_ae_eq_two hx hn hQ h4 i U u1 u2 wθ rfl rfl hxi (fun _ => rfl) hwθ_sph hwθ_orth
    have hsum_eq := integral_congr_ae hpw2
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi), smul_eq_mul] at hsum_eq
    have hwm : ∀ j k : Fin n, MeasurableSet (wedge j k) := fun j k => by
      have hcm : ∀ v : X, Measurable (fun θ : ℝ => dot v (wθ θ)) := fun v => by
        have : (fun θ : ℝ => dot v (wθ θ)) = fun θ =>
            v 0 * (Real.cos θ * u1 0 + Real.sin θ * u2 0) +
            v 1 * (Real.cos θ * u1 1 + Real.sin θ * u2 1) +
            v 2 * (Real.cos θ * u1 2 + Real.sin θ * u2 2) := by
          ext θ; simp [dot, wθ, Fin.sum_univ_three]
        rw [this]; fun_prop
      exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hcm (normalOf k i j))).inter
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hcm (normalOf i j k)))
    have hwi : ∀ j k : Fin n, IntegrableOn
        (fun θ : ℝ => if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0)
        (Ioo (-Real.pi) Real.pi) := by
      intro j k; split_ifs
      · exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).indicator (hwm j k)
      · exact integrable_zero _ _ _
    have hsum_eq' : (∑ j : Fin n, ∫ θ in Ioo (-Real.pi) Real.pi, ∑ k : Fin n,
        if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0) = (Real.pi - -Real.pi) * 2 := by
      rw [← integral_finsetSum Finset.univ
        (fun j _ => integrable_finsetSum Finset.univ fun k _ => hwi j k)]
      exact hsum_eq
    have hev : ∀ j k : Fin n,
        ∫ θ in Ioo (-Real.pi) Real.pi, (if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0) =
          if face x i j k then ang i j k else 0 := by
      intro j k; split_ifs with hf
      · exact hwedge (hnorm_spec hf.cycle.cycle).1 (hnorm_spec hf).1
          (hnorm_spec hf.cycle.cycle).2.2.1 (hnorm_spec hf).2.1 (hnorm_abs_lt hf.cycle)
      · simp
    calc (∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang i j k else 0)
        = ∑ j : Fin n, ∫ θ in Ioo (-Real.pi) Real.pi, ∑ k : Fin n,
            if face x i j k then (wedge j k).indicator (fun _ => (1 : ℝ)) θ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum Finset.univ fun k _ => hwi j k]
          exact Finset.sum_congr rfl fun k _ => (hev j k).symm
      _ = 4 * Real.pi := by linarith [hsum_eq']
  -- Step 5: Combine Girard + hsum_area + hsum_ang + net.face_sum!
  have hFord_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
      12 * (n : ℝ) - 24 := by
    have hg_sum : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then (4 * Real.pi * (s2Prob (triSet i j k)).toReal) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if face x i j k then (ang i j k + ang j k i + ang k i j - Real.pi) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        split_ifs with hf <;> [exact hgirard i j k hf; rfl]
    have hlhs : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then (4 * Real.pi * (s2Prob (triSet i j k)).toReal) else 0) = 24 * Real.pi := by
      have : ∀ i j k : Fin n,
          (if face x i j k then 4 * Real.pi * (s2Prob (triSet i j k)).toReal else 0) =
            4 * Real.pi * (if face x i j k then (s2Prob (triSet i j k)).toReal else 0) := by
        intro i j k; split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum]; rw [hsum_area]; ring
    have hrhs_rot :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang i j k else 0) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang j k i else 0) ∧
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang i j k else 0) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang k i j else 0) := by
      constructor
      · calc _ = ∑ j, ∑ k, ∑ i, if face x j k i then ang j k i else 0 := rfl
          _ = ∑ j, ∑ i, ∑ k, if face x j k i then ang j k i else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, if face x j k i then ang j k i else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by
              have : face x j k i ↔ face x i j k := ⟨fun h => h.cycle.cycle, fun h => h.cycle⟩
              simp [this]
      · calc _ = ∑ k, ∑ i, ∑ j, if face x k i j then ang k i j else 0 := rfl
          _ = ∑ i, ∑ j, ∑ k, if face x k i j then ang k i j else 0 := by
              refine Finset.sum_comm.trans ?_
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by
              have : face x k i j ↔ face x i j k := ⟨fun h => h.cycle, fun h => h.cycle.cycle⟩
              simp [this]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then (ang i j k + ang j k i + ang k i j - Real.pi) else 0) =
        3 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then ang i j k else 0) -
          Real.pi * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) := by
      have : ∀ i j k : Fin n,
          (if face x i j k then ang i j k + ang j k i + ang k i j - Real.pi else 0) =
          (if face x i j k then ang i j k else 0) + (if face x i j k then ang j k i else 0) +
            (if face x i j k then ang k i j else 0) - Real.pi * (if face x i j k then (1 : ℝ) else 0) := by
        intro i j k; split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hrhs_rot.1, hrhs_rot.2]
    have htot_a : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then ang i j k else 0) = 4 * Real.pi * (n : ℝ) := by
      simp_rw [hsum_ang]; simp [mul_comm, mul_left_comm]
    rw [hlhs, hsplit, htot_a] at hg_sum
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    nlinarith [Real.pi_pos]
  have hfs := net.face_sum hx hQ h4 (fun _ _ => (1 : ℝ))
  simp only [show (1 : ℝ) + 1 + 1 = 3 by norm_num] at hfs
  have h3F : 3 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
      6 * (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) := by
    have : ∀ i j k : Fin n, (if face x i j k then (3 : ℝ) else 0) =
        3 * (if face x i j k then (1 : ℝ) else 0) := by intro i j k; split_ifs <;> ring
    have hl : 3 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (3 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => (this i j k).symm
    exact hl.trans hfs
  refine ⟨hsum_area, hsum_ang, hFord_eq, ?_⟩
  linarith [hFord_eq, h3F]

lemma delaunay_edge_card_eq {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x) :
    (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) = 6 * (n : ℝ) - 12 :=
  (delaunay_face_summary hx hn hQ h4).2.2.2

lemma delaunay_edge_card_le {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (h4 : noFour x) :
    (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) ≤ 6 * (n : ℝ) := by
  linarith [delaunay_edge_card_eq hx hn hQ h4]

end GeoSmoothMellin
