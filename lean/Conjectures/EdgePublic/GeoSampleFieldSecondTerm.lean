import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MollifyExt
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2Boundary
import Conjectures.EdgePublic.GeoSampleFieldSecondTerm.BoundaryMirror
import Conjectures.EdgePublic.GeoSampleFieldSecondTerm.InteriorBound

theorem Conjectures.EdgePublic.GeoSampleFieldSecondTerm : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let jac := fun (U : Field) z => dx (fun w => (U.1 w).re) z * dy (fun w => (U.1 w).im) z -
 dy (fun w => (U.1 w).re) z * dx (fun w => (U.1 w).im) z

∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω → IsCompact (closure Ω) →
 (∀ z ∈ frontier Ω, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ⊤ f ∧
 f z = 0 ∧ (dx f z ≠ 0 ∨ dy f z ≠ 0) ∧ ∀ w ∈ Metric.ball z r, (w ∈ Ω ↔ f w < 0)) →
let avg := fun (D : Set ℂ) (f : ℂ → ℝ) => ∫ z in D, f z

let G := fun (K h : ℝ) (U : Field) z =>
 (‖X U z‖^2 + ‖Y U z‖^2 + (B U z-h)^2 + K^2*(1-‖U.1 z‖^2)^2/4)/2
let minim := fun K h U => ok U ∧ ∀ W, ok W → avg Ω (G K h U) ≤ avg Ω (G K h W)
let Z := fun (U : Field) => {z ∈ closure Ω | U.1 z = 0}

∀ A : ℝ, 0 < A → ∃ C M : ℝ, 0 < C ∧ 1 < M ∧
 ∀ K h : ℝ, M ≤ K → 0 < h → h ≤ A*K^2 →
 ∀ U, minim K h U → ∀ z ∈ closure Ω,
 let L := max 2 (Real.log (K/Real.sqrt h))
 |B U z-h| ≤ L/2+Real.log L/4+C)) := by
  classical
  dsimp only
  intro Ω hOpen hConn hComp hFr A hA
  have hFrS : ∀ z ∈ frontier Ω, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
      f z = 0 ∧ (GeoFreeBdy.dx f z ≠ 0 ∨ GeoFreeBdy.dy f z ≠ 0) ∧
      ∀ w ∈ Metric.ball z r, (w ∈ Ω ↔ f w < 0) := fun z hz => by
    obtain ⟨f, r, hr, hf, hf0, hg, hiff⟩ := hFr z hz
    exact ⟨f, r, hr, hf.of_le GeoFreeBdy.smTop_le_top, hf0, hg, hiff⟩
  have hΩ : GeoFreeBdy.SmoothDom Ω := ⟨hOpen, hConn, hComp, hFrS⟩
  obtain ⟨K₀, C_g, hK₀, hCg, hmp2⟩ := GeoMovingDisc.mp2_grad_bound hΩ hA
  obtain ⟨r_bd, C_bd, hr_bd, hC_bd, hmt2⟩ := GeoAnMI1.mt2_boundary_bound hΩ hCg
  obtain ⟨C_d, H_0, C_int, hCd_1, hCd_sA, hH0_1, _hCint_1, hint⟩ :=
    GeoAnMI1.mt_interior_bound hΩ hA hCg
  obtain ⟨C_r, hCr_pos, hCr⟩ := GeoMovingDisc.exists_ramp_deriv_bound
  obtain ⟨R_dom, hRdom⟩ := hComp.isBounded.subset_closedBall (0 : ℂ)
  let D : ℝ := max 1 (2 * max R_dom 0)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hΩD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hx' : ‖x‖ ≤ max R_dom 0 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hRdom hx : ‖x‖ ≤ R_dom).trans (le_max_left _ _)
    have hy' : ‖y‖ ≤ max R_dom 0 :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hRdom hy : ‖y‖ ≤ R_dom).trans (le_max_left _ _)
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * max R_dom 0 := by linarith only [hx', hy']
      _ ≤ D := le_max_right _ _
  let C_mp1 : ℝ := Real.log (2 * D) / 2 + 8 * C_r ^ 2 + 4 * C_r * C_g + C_g + 1
  let H_1 : ℝ := max H_0 ((C_d / r_bd) ^ 2)
  have hH1_1 : 1 ≤ H_1 := hH0_1.trans (le_max_left _ _)
  let M : ℝ := max K₀ 2
  let C : ℝ := max (Real.log H_1 / 4 + C_mp1) (Real.log C_d / 2 + max C_bd C_int) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ Real.log C_d := Real.log_nonneg hCd_1
    have h2 : 1 ≤ max C_bd C_int := hC_bd.trans (le_max_left _ _)
    have h3 : Real.log C_d / 2 + max C_bd C_int ≤ max (Real.log H_1 / 4 + C_mp1) (Real.log C_d / 2 + max C_bd C_int) :=
      le_max_right _ _
    dsimp [C]; linarith only [h1, h2, h3]
  have hM_gt1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_right K₀ 2)
  refine ⟨C, M, hC_pos, hM_gt1, fun K h hKM hh hhAK U hU z hz => ?_⟩
  have hK₀_le : K₀ ≤ K := (le_max_left _ _).trans hKM
  have hK_ge1 : 1 ≤ K := hK₀.trans hK₀_le
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hCd_pos : 0 < C_d := lt_of_lt_of_le one_pos hCd_1
  have hE_eq : ∀ W : GeoFreeBdy.Field,
      (∫ w in Ω, (‖GeoFreeBdy.covX W w‖ ^ 2 + ‖GeoFreeBdy.covY W w‖ ^ 2 +
        (GeoFreeBdy.B W w - h) ^ 2 + K ^ 2 * (1 - ‖W.1 w‖ ^ 2) ^ 2 / 4) / 2) =
      GeoMovingDisc.hEnergy Ω K h W := fun W => by
    dsimp only [GeoMovingDisc.hEnergy, GeoFreeBdy.energy]
    congr 1; ext w; exact (GeoMovingDisc.hDens_eq K h W w).symm
  have hU_S : GeoFreeBdy.okS U :=
    ⟨hU.1.1.of_le GeoFreeBdy.smTop_le_top, hU.1.2.1.of_le GeoFreeBdy.smTop_le_top,
      hU.1.2.2.of_le GeoFreeBdy.smTop_le_top⟩
  have hU_min : GeoMovingDisc.hMin Ω K h U :=
    ⟨hU_S, fun W hW =>
      GeoFreeBdy.Mollify.analytic_min_implies_smooth_min hΩ
        (GeoMovingDisc.hCoeffsOk Ω hK_pos h)
        (fun V hV => by
          change GeoMovingDisc.hEnergy Ω K h U ≤ GeoMovingDisc.hEnergy Ω K h V
          rw [← hE_eq U, ← hE_eq V]
          exact hU.2 V hV)
        hW⟩
  have hgrad := hmp2 hK₀_le hh hhAK hU_min
  set L : ℝ := max 2 (Real.log (K / Real.sqrt h))
  change |GeoFreeBdy.B U z - h| ≤ L / 2 + Real.log L / 4 + C
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  by_cases hreg : h < H_1 * L
  · have hmp1 := GeoMovingDisc.mp1_pointwise hΩ hD1 hΩD hCg hCr_pos hCr hK_ge1 hU_min hgrad z hz
    have hlogK : Real.log K = Real.log (K / Real.sqrt h) + Real.log h / 2 := by
      rw [Real.log_div hK_pos.ne' hsh_pos.ne', Real.log_sqrt hh.le]; ring
    have hlogh : Real.log h ≤ Real.log H_1 + Real.log L := by
      rw [← Real.log_mul (by linarith only [hH1_1]) hL_pos.ne']
      exact Real.log_le_log hh hreg.le
    have hlogQ : Real.log (K / Real.sqrt h) ≤ L := le_max_right _ _
    have hC_ge : Real.log H_1 / 4 + C_mp1 ≤ C := by
      have h1 : Real.log H_1 / 4 + C_mp1 ≤ max (Real.log H_1 / 4 + C_mp1) (Real.log C_d / 2 + max C_bd C_int) :=
        le_max_left _ _
      dsimp [C]; linarith only [h1]
    dsimp [C_mp1] at hmp1 hC_ge
    linarith only [hmp1, hlogK, hlogh, hlogQ, hC_ge]
  · push Not at hreg
    set d : ℝ := C_d * Real.sqrt (L / h)
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hH0L : H_0 * L ≤ h := (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le).trans hreg
    have hd_le_rbd : d ≤ r_bd := by
      have h1 : L / h ≤ (r_bd / C_d) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hh (by positivity)]
        have h2 : (C_d / r_bd) ^ 2 * L ≤ h :=
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hL_pos.le).trans hreg
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r_bd)
        have h4 : (C_d / r_bd) ^ 2 * L * r_bd ^ 2 = L * C_d ^ 2 := by field_simp [hr_bd.ne']
        linarith only [h3, h4]
      have h2 : Real.sqrt (L / h) ≤ r_bd / C_d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ r_bd / C_d)]; exact Real.sqrt_le_sqrt h1
      calc d = C_d * Real.sqrt (L / h) := rfl
        _ ≤ C_d * (r_bd / C_d) := mul_le_mul_of_nonneg_left h2 hCd_pos.le
        _ = r_bd := by field_simp [hCd_pos.ne']
    have heq_Kd : K * d = C_d * (K / Real.sqrt h) * Real.sqrt L := by
      dsimp [d]; rw [Real.sqrt_div hL_pos.le]; field_simp [hsh_pos.ne']
    have hKd_ge1 : 1 ≤ K * d := by
      have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hsh_le : Real.sqrt h ≤ Real.sqrt A * K := by
        rw [← Real.sqrt_sq hK_pos.le, ← Real.sqrt_mul hA.le]; exact Real.sqrt_le_sqrt hhAK
      have hQ_ge : 1 / Real.sqrt A ≤ K / Real.sqrt h := by
        rw [div_le_div_iff₀ hsA_pos hsh_pos]; linarith only [hsh_le]
      have hsL_ge1 : 1 ≤ Real.sqrt L := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_ge2])
      have h1 : 8 ≤ C_d * (K / Real.sqrt h) := by
        have h2 := mul_le_mul hCd_sA hQ_ge (by positivity) hCd_pos.le
        have h3 : 8 * Real.sqrt A * (1 / Real.sqrt A) = 8 := by field_simp [hsA_pos.ne']
        linarith only [h2, h3]
      rw [heq_Kd]
      have h2 := mul_le_mul h1 hsL_ge1 zero_le_one (by positivity)
      linarith only [h2]
    have hlogKd : Real.log (K * d) ≤ L + Real.log L / 2 + Real.log C_d := by
      rw [heq_Kd, Real.log_mul (by positivity) (by positivity), Real.log_mul hCd_pos.ne' (by positivity),
          Real.log_sqrt hL_pos.le]
      have hlogQ : Real.log (K / Real.sqrt h) ≤ L := le_max_right _ _
      linarith only [hlogQ]
    have hC_ge_bd : Real.log C_d / 2 + C_bd ≤ C := by
      have h1 : C_bd ≤ max C_bd C_int := le_max_left _ _
      have h2 : Real.log C_d / 2 + max C_bd C_int ≤
          max (Real.log H_1 / 4 + C_mp1) (Real.log C_d / 2 + max C_bd C_int) := le_max_right _ _
      dsimp [C]; linarith only [h1, h2]
    have hC_ge_int : Real.log C_d / 2 + C_int ≤ C := by
      have h1 : C_int ≤ max C_bd C_int := le_max_right _ _
      have h2 : Real.log C_d / 2 + max C_bd C_int ≤
          max (Real.log H_1 / 4 + C_mp1) (Real.log C_d / 2 + max C_bd C_int) := le_max_right _ _
      dsimp [C]; linarith only [h1, h2]
    by_cases hball : Metric.closedBall z (16 * d) ⊆ Ω
    · have hzΩ : z ∈ Ω := hball (Metric.mem_closedBall_self (by positivity))
      have h1 := hint hK_ge1 hh hhAK hH0L hU_min hgrad hzΩ hball
      change |GeoFreeBdy.B U z - h| ≤ (1 / 2 : ℝ) * Real.log (K * d) + C_int at h1
      linarith only [h1, hlogKd, hC_ge_int]
    · have h1 := hmt2 hK_ge1 hh hd_pos hd_le_rbd hKd_ge1 hU_min hgrad hz hball
      linarith only [h1, hlogKd, hC_ge_bd]
