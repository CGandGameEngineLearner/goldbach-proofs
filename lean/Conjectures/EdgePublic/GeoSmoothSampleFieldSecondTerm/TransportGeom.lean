import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.BoundaryMirror
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2Interior

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Module 4a: Far-Disk Hull Geometry, Smooth Radial Densities, and Flux 1-Form

Provides:
1. `exists_far_disk_hull`: for any `z ∈ Ω` and `0 < d ≤ d_max` with `closedBall z (16 d) ⊆ Ω`,
   constructs `z_far` with `4 r_far ≤ ‖z_far - z‖ ≤ 64 r_far`, `closedBall z_far r_far ⊆ Ω`, and
   every convex combination `x = (1 - t) a + t b` (`a ∈ closedBall z d`, `b ∈ closedBall z_far r_far`)
   satisfying `closedBall x (c_hull * (d + ‖x - z‖)) ⊆ Ω`.
2. Fixed smooth unit-scale probability densities `phiAnn` (radial, supported on `1/2 ≤ ‖u‖ ≤ 1`),
   `phiDisc` (supported on `‖u‖ ≤ 1`), and `a0Unit` (`a0Unit t = 2 π ∫_0^t s phiAnnRad s ds`)
   with `C^3` coordinate-derivative bounds.
3. Rescaled `pDens z d`, `xiDens z_far r_far`, and flux 1-form `(alpha1, alpha2)` satisfying
   `dx (alpha2 z d m) x - dy (alpha1 z d m) x = 2 π m pDens z d x`, vanishing on `‖x - z‖ ≤ d/2`,
   and equalling `m * (etaX z, etaY z)` on `‖x - z‖ ≥ d`.
-/

/-- Far-disk convex-hull clearance lemma for interior points `closedBall z (16 d) ⊆ Ω`. -/
lemma exists_far_disk_hull {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ (r_far c_hull d_max : ℝ),
      0 < r_far ∧ 0 < c_hull ∧ c_hull ≤ 1 / 8 ∧ 0 < d_max ∧ d_max ≤ r_far / 8 ∧
      ∀ {z : ℂ} {d : ℝ}, z ∈ Ω → 0 < d → d ≤ d_max →
        Metric.closedBall z (16 * d) ⊆ Ω →
        ∃ z_far : ℂ,
          4 * r_far ≤ ‖z_far - z‖ ∧ ‖z_far - z‖ ≤ 64 * r_far ∧
          Metric.closedBall z_far r_far ⊆ Ω ∧
          ∀ a ∈ Metric.closedBall z d, ∀ b ∈ Metric.closedBall z_far r_far,
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              let x : ℂ := ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b
              Metric.closedBall x (c_hull * (d + ‖x - z‖)) ⊆ Ω := by
  obtain ⟨charts, r_min, _ρ_min, δ_min, _M_max, hr_min, _hρ_min, hδ_min, _hM_max, hcharts, hcover⟩ :=
    exists_fermi_cover hΩ
  let τ_f : ℝ := min (r_min / 4) (δ_min / 2)
  have hτf_pos : 0 < τ_f := lt_min (by linarith only [hr_min]) (by linarith only [hδ_min])
  have hτf_r : τ_f ≤ r_min / 4 := min_le_left _ _
  have hτf_δ : τ_f ≤ δ_min / 2 := min_le_right _ _
  let r_int : ℝ := τ_f / 8
  let r_far : ℝ := τ_f / 64
  let c_hull : ℝ := 1 / 8
  let d_max : ℝ := τ_f / 512
  refine ⟨r_far, c_hull, d_max, by positivity, by norm_num, le_rfl, by positivity,
    by dsimp [d_max, r_far]; linarith only [hτf_pos], ?_⟩
  intro z d hz hd hd_max hball16
  have hz_cl : z ∈ closure Ω := subset_closure hz
  by_cases hint : Metric.closedBall z r_int ⊆ Ω
  · refine ⟨z + (r_int / 2 : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      have h1 : (r_int / 2 : ℂ) = ((r_int / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_of_nonneg (by positivity)]
      dsimp [r_int, r_far]; linarith only [hτf_pos]
    · rw [add_sub_cancel_left]
      have h1 : (r_int / 2 : ℂ) = ((r_int / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_of_nonneg (by positivity)]
      dsimp [r_int, r_far]; linarith only [hτf_pos]
    · intro w hw
      have hwf : ‖w - (z + (r_int / 2 : ℂ))‖ ≤ r_far := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h1 : (r_int / 2 : ℂ) = ((r_int / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hfz : ‖(r_int / 2 : ℂ)‖ = r_int / 2 := by rw [h1, Complex.norm_of_nonneg (by positivity)]
      have hwz : ‖w - z‖ ≤ r_int := by
        calc ‖w - z‖ = ‖(w - (z + (r_int / 2 : ℂ))) + (r_int / 2 : ℂ)‖ := by congr 1; ring
          _ ≤ ‖w - (z + (r_int / 2 : ℂ))‖ + ‖(r_int / 2 : ℂ)‖ := norm_add_le _ _
          _ ≤ r_far + r_int / 2 := by linarith only [hwf, hfz]
          _ ≤ r_int := by dsimp [r_far, r_int]; linarith only [hτf_pos]
      exact hint (by simpa [Metric.mem_closedBall, dist_eq_norm] using hwz)
    · intro a ha b hb t ht x w hw
      have ha' : ‖a - z‖ ≤ d := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
      have hb' : ‖b - (z + (r_int / 2 : ℂ))‖ ≤ r_far := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hb
      have h1 : (r_int / 2 : ℂ) = ((r_int / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hfz : ‖(r_int / 2 : ℂ)‖ = r_int / 2 := by rw [h1, Complex.norm_of_nonneg (by positivity)]
      have hbz : ‖b - z‖ ≤ r_int / 2 + r_far := by
        calc ‖b - z‖ = ‖(b - (z + (r_int / 2 : ℂ))) + (r_int / 2 : ℂ)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ ≤ r_far + r_int / 2 := by linarith only [hb', hfz]
          _ = r_int / 2 + r_far := by ring
      have hxz : ‖x - z‖ ≤ r_int / 2 + r_far := by
        have heq : x - z = ((1 - t : ℝ) : ℂ) * (a - z) + (t : ℂ) * (b - z) := by
          dsimp [x]; push_cast; ring
        rw [heq]
        calc _ ≤ ‖((1 - t : ℝ) : ℂ) * (a - z)‖ + ‖(t : ℂ) * (b - z)‖ := norm_add_le _ _
          _ = (1 - t) * ‖a - z‖ + t * ‖b - z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Complex.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * (r_int / 2 + r_far) + t * (r_int / 2 + r_far) := by
              have hd_le : d ≤ r_int / 2 + r_far := by dsimp [d_max, r_int, r_far] at hd_max ⊢; linarith only [hd_max, hτf_pos]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (ha'.trans hd_le) (sub_nonneg.mpr ht.2))
                (mul_le_mul_of_nonneg_left hbz ht.1)
          _ = r_int / 2 + r_far := by ring
      have hwx : ‖w - x‖ ≤ c_hull * (d + ‖x - z‖) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hwz : ‖w - z‖ ≤ r_int := by
        calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by congr 1; ring
          _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
          _ ≤ c_hull * (d + ‖x - z‖) + ‖x - z‖ := by linarith only [hwx]
          _ ≤ r_int := by
              dsimp [c_hull, d_max, r_int, r_far] at hd_max hxz ⊢
              linarith only [hd_max, hxz, hτf_pos]
      exact hint (by simpa [Metric.mem_closedBall, dist_eq_norm] using hwz)
  · have hnot_rmin : ¬ Metric.closedBall z r_min ⊆ Ω := fun hsub =>
      hint ((Metric.closedBall_subset_closedBall (by dsimp [r_int]; linarith only [hτf_r, hr_min])).trans hsub)
    obtain ⟨c, hc_mem, hz_b⟩ := (hcover z hz_cl).resolve_left hnot_rmin
    obtain ⟨hr_c, _hρ_c, hδ_c, _⟩ := hcharts c hc_mem
    have hz_b' : z ∈ Metric.ball c.p₀ c.r_cov :=
      Metric.ball_subset_ball (by linarith only [c.hr_cov]) hz_b
    obtain ⟨p, hp_mem, hp_eq⟩ := c.hcov z ⟨hz_b', hz_cl⟩
    set s₀ := p.1
    set τ₀ := p.2
    obtain ⟨q_near, hq_near_fr, hzq_near⟩ :=
      exists_frontier_near_of_not_closedBall hΩ hz_cl (by positivity : 0 < r_int) hint
    have hτ₀_le : τ₀ ≤ τ_f / 4 := by
      have h1 := c.htau_dist z ⟨hz_b', hz_cl⟩ p hp_mem hp_eq q_near hq_near_fr
      dsimp [r_int] at hzq_near; linarith only [h1, hzq_near]
    have hτ₀_gt : 16 * d < τ₀ := by
      by_contra hle; push Not at hle
      let q₀ : ℂ := c.Psi (s₀, 0)
      have hq₀_fr : q₀ ∈ frontier Ω :=
        c.hmem_fr s₀ ⟨by linarith only [hp_mem.1.1, c.hρ], by linarith only [hp_mem.1.2, c.hρ]⟩
      have hzq₀ : ‖q₀ - z‖ = τ₀ := by
        have heq : q₀ - z = (-(τ₀ : ℂ)) * c.nu s₀ := by
          rw [← hp_eq]; dsimp [q₀, FermiChart.Psi, s₀, τ₀]; simp
        rw [heq, norm_mul, norm_neg, Complex.norm_of_nonneg hp_mem.2.1, c.nu_norm s₀, mul_one]
      have hq₀_mem : q₀ ∈ Metric.closedBall z (16 * d) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hzq₀]; exact hle
      exact hq₀_fr.2 (by rw [hΩ.1.interior_eq]; exact hball16 hq₀_mem)
    set z_far : ℂ := c.Psi (s₀, τ_f)
    have hdist_zf : ‖z_far - z‖ = τ_f - τ₀ := by
      have heq : z_far - z = ((τ_f - τ₀ : ℝ) : ℂ) * c.nu s₀ := by
        rw [← hp_eq]; dsimp [z_far, FermiChart.Psi, s₀, τ₀]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_of_nonneg (by linarith only [hτ₀_le, hτf_pos]), c.nu_norm s₀, mul_one]
    have h_hull : ∀ a ∈ Metric.closedBall z d, ∀ b ∈ Metric.closedBall z_far r_far,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let x : ℂ := ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b
          Metric.closedBall x (c_hull * (d + ‖x - z‖)) ⊆ Ω := by
      intro a ha b hb t ht x
      have ha' : ‖a - z‖ ≤ d := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
      have hb' : ‖b - z_far‖ ≤ r_far := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
      let τ_x : ℝ := (1 - t) * τ₀ + t * τ_f
      have hτx_lo : τ₀ ≤ τ_x := by
        dsimp [τ_x]; nlinarith only [hτ₀_le, hτf_pos, ht.1, ht.2]
      have hτx_hi : τ_x ≤ τ_f := by
        dsimp [τ_x]; nlinarith only [hτ₀_le, hτf_pos, ht.1, ht.2]
      have hτx_pos : 0 < τ_x := by linarith only [hτ₀_gt, hd, hτx_lo]
      let p_x : ℂ := c.Psi (s₀, τ_x)
      have hp_x_mem_box : (s₀, τ_x) ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) ×ˢ Set.Icc (0 : ℝ) (c.δ / 2) :=
        ⟨hp_mem.1, ⟨hτx_pos.le, hτx_hi.trans (hτf_δ.trans (by linarith only [hδ_c]))⟩⟩
      have hp_x_Ω : p_x ∈ Ω :=
        (c.hmem_Ω (s₀, τ_x) ⟨⟨by linarith only [hp_mem.1.1, c.hρ], by linarith only [hp_mem.1.2, c.hρ]⟩,
          ⟨by linarith only [hτx_pos, c.hδ], by linarith only [hp_x_mem_box.2.2, c.hδ]⟩⟩).mpr hτx_pos
      have hp_x_z : ‖p_x - z‖ = τ_x - τ₀ := by
        have heq : p_x - z = ((τ_x - τ₀ : ℝ) : ℂ) * c.nu s₀ := by
          rw [← hp_eq]; dsimp [p_x, FermiChart.Psi, s₀, τ₀]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hτx_lo), c.nu_norm s₀, mul_one]
      have hp_x_ball : p_x ∈ Metric.ball c.p₀ c.r_cov := by
        have hzp : ‖z - c.p₀‖ < c.r_cov / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b
        have htri : ‖p_x - c.p₀‖ ≤ ‖p_x - z‖ + ‖z - c.p₀‖ := by
          calc ‖p_x - c.p₀‖ = ‖(p_x - z) + (z - c.p₀)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        rw [Metric.mem_ball, dist_eq_norm]
        linarith only [htri, hp_x_z, hzp, hτx_hi, hp_mem.2.1, hτf_r, hr_c, c.hr_cov]
      have hdist_px : ∀ q ∈ frontier Ω, τ_x / 2 ≤ ‖p_x - q‖ := fun q hq => by
        have := c.htau_dist p_x ⟨hp_x_ball, subset_closure hp_x_Ω⟩ (s₀, τ_x) hp_x_mem_box rfl q hq
        linarith only [this]
      have hpx_sub : Metric.closedBall p_x (3 / 8 * τ_x) ⊆ Ω := by
        by_contra hnot
        obtain ⟨q, hq_fr, hpq⟩ :=
          exists_frontier_near_of_not_closedBall hΩ (subset_closure hp_x_Ω) (by positivity) hnot
        linarith only [hdist_px q hq_fr, hpq, hτx_pos]
      have hx_px : ‖x - p_x‖ ≤ τ_x / 16 := by
        have hpx_lin : p_x = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * z_far := by
          rw [← hp_eq]; dsimp [p_x, z_far, FermiChart.Psi, τ_x, s₀, τ₀]; push_cast; ring
        have heq : x - p_x = ((1 - t : ℝ) : ℂ) * (a - z) + (t : ℂ) * (b - z_far) := by
          rw [hpx_lin]; dsimp [x]; push_cast; ring
        rw [heq]
        calc _ ≤ ‖((1 - t : ℝ) : ℂ) * (a - z)‖ + ‖(t : ℂ) * (b - z_far)‖ := norm_add_le _ _
          _ = (1 - t) * ‖a - z‖ + t * ‖b - z_far‖ := by
              rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Complex.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * (τ₀ / 16) + t * (τ_f / 16) := by
              refine add_le_add (mul_le_mul_of_nonneg_left (by linarith only [ha', hτ₀_gt]) (sub_nonneg.mpr ht.2))
                (mul_le_mul_of_nonneg_left (by dsimp [r_far] at hb'; linarith only [hb', hτf_pos]) ht.1)
          _ = τ_x / 16 := by dsimp [τ_x]; ring
      have hxz : ‖x - z‖ ≤ (17 / 16) * τ_x := by
        have htri : ‖x - z‖ ≤ ‖x - p_x‖ + ‖p_x - z‖ := by
          calc ‖x - z‖ = ‖(x - p_x) + (p_x - z)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        linarith only [htri, hx_px, hp_x_z, hp_mem.2.1]
      intro w hw
      have hwx : ‖w - x‖ ≤ c_hull * (d + ‖x - z‖) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hw_px : ‖w - p_x‖ ≤ 3 / 8 * τ_x := by
        have htri : ‖w - p_x‖ ≤ ‖w - x‖ + ‖x - p_x‖ := by
          calc ‖w - p_x‖ = ‖(w - x) + (x - p_x)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        have hd_le : d ≤ τ_x / 16 := by linarith only [hτ₀_gt, hτx_lo]
        dsimp [c_hull] at hwx
        linarith only [htri, hwx, hx_px, hxz, hd_le, hτx_pos]
      exact hpx_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_px)
    refine ⟨z_far, ?_, ?_, ?_, h_hull⟩
    · rw [hdist_zf]; dsimp [r_far]; linarith only [hτ₀_le, hτf_pos]
    · rw [hdist_zf]; dsimp [r_far]; linarith only [hp_mem.2.1, hτf_pos]
    · have h1 := h_hull z (Metric.mem_closedBall_self hd.le) z_far (Metric.mem_closedBall_self (by positivity))
        1 ⟨zero_le_one, le_rfl⟩
      dsimp only at h1
      have hx1 : ((1 - (1 : ℝ) : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) * z_far = z_far := by simp
      rw [hx1] at h1
      refine (Metric.closedBall_subset_closedBall ?_).trans h1
      rw [hdist_zf]; dsimp [c_hull, r_far]; linarith only [hτ₀_le, hd, hτf_pos]

/-! ### Part 2: Fixed Smooth Unit-Scale Radial Densities and Flux 1-Form -/

/-- Radial profile for the annular probability density supported on `1/2 ≤ s ≤ 1`. -/
noncomputable def phiAnnRadRaw (s : ℝ) : ℝ :=
  ramp ((1 - s ^ 2) / (1 - (3 / 4 : ℝ) ^ 2)) *
  (1 - ramp (((5 / 8 : ℝ) ^ 2 - s ^ 2) / ((5 / 8 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)))

/-- Unnormalized smooth annular bump on `ℂ` supported on `1/2 ≤ ‖u‖ ≤ 1`. -/
noncomputable def phiAnnRaw (u : ℂ) : ℝ :=
  radCut (3 / 4) 1 u * (1 - radCut (1 / 2) (5 / 8) u)

lemma phiAnnRaw_eq_rad (u : ℂ) : phiAnnRaw u = phiAnnRadRaw ‖u‖ := by
  dsimp [phiAnnRaw, phiAnnRadRaw, radCut]; norm_num

lemma contDiff_phiAnnRaw : ContDiff ℝ smTop phiAnnRaw :=
  (contDiff_radCut (3 / 4) 1).mul (contDiff_const.sub (contDiff_radCut (1 / 2) (5 / 8)))

lemma contDiff_phiAnnRadRaw : ContDiff ℝ smTop phiAnnRadRaw := by
  unfold phiAnnRadRaw
  exact (contDiff_ramp.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)).mul
    (contDiff_const.sub (contDiff_ramp.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))

lemma phiAnnRaw_nonneg (u : ℂ) : 0 ≤ phiAnnRaw u := by
  dsimp [phiAnnRaw]
  exact mul_nonneg (radCut_mem_Icc _ _ u).1 (sub_nonneg.mpr (radCut_mem_Icc _ _ u).2)

lemma phiAnnRadRaw_nonneg (s : ℝ) : 0 ≤ phiAnnRadRaw s := by
  dsimp [phiAnnRadRaw]
  exact mul_nonneg (ramp_mem_Icc _).1 (sub_nonneg.mpr (ramp_mem_Icc _).2)

lemma phiAnnRaw_zero_of_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : phiAnnRaw u = 0 := by
  dsimp [phiAnnRaw]
  rw [radCut_one_of_le (by norm_num) (by norm_num) hu]; ring

lemma phiAnnRaw_zero_of_ge {u : ℂ} (hu : 1 ≤ ‖u‖) : phiAnnRaw u = 0 := by
  dsimp [phiAnnRaw]
  rw [radCut_zero_of_ge (by norm_num) (by norm_num) hu]; ring

lemma phiAnnRadRaw_zero_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) : phiAnnRadRaw s = 0 := by
  have h := phiAnnRaw_zero_of_le (u := (s : ℂ)) (by rw [Complex.norm_of_nonneg hs0]; exact hs)
  rwa [phiAnnRaw_eq_rad, Complex.norm_of_nonneg hs0] at h

lemma phiAnnRadRaw_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : phiAnnRadRaw s = 0 := by
  have h := phiAnnRaw_zero_of_ge (u := (s : ℂ)) (by rw [Complex.norm_of_nonneg (by linarith only [hs])]; exact hs)
  rwa [phiAnnRaw_eq_rad, Complex.norm_of_nonneg (by linarith only [hs])] at h

lemma phiAnnRaw_one_on {u : ℂ} (h1 : 5 / 8 ≤ ‖u‖) (h2 : ‖u‖ ≤ 3 / 4) : phiAnnRaw u = 1 := by
  dsimp [phiAnnRaw]
  rw [radCut_one_of_le (by norm_num) (by norm_num) h2,
      radCut_zero_of_ge (by norm_num) (by norm_num) h1]; ring

lemma hasCompactSupport_phiAnnRaw : HasCompactSupport phiAnnRaw :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun u hu => by
    by_contra hn
    exact hu (phiAnnRaw_zero_of_ge (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hn)).le)

lemma integrable_phiAnnRaw : Integrable phiAnnRaw :=
  contDiff_phiAnnRaw.continuous.integrable_of_hasCompactSupport hasCompactSupport_phiAnnRaw

/-- Normalization constant for `phiAnn`. -/
noncomputable def zAnn : ℝ := ∫ u : ℂ, phiAnnRaw u

lemma zAnn_pos : 0 < zAnn := by
  let S : Set ℂ := {u : ℂ | 5 / 8 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 4}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const) |>.measurableSet
  have hS_sub : S ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := fun u hu => by simpa [Metric.mem_closedBall] using hu.2
  have hS_fin : volume S ≠ ⊤ := ((measure_mono hS_sub).trans_lt measure_closedBall_lt_top).ne
  have hS_vol : 0 < (volume S).toReal := by
    have hdisj : Disjoint (Metric.ball (0 : ℂ) (5 / 8)) S := Set.disjoint_left.mpr fun u h1 h2 => by
      have h1' : ‖u‖ < 5 / 8 := by simpa [Metric.mem_ball] using h1
      linarith only [h1', h2.1]
    have hunion : Metric.ball (0 : ℂ) (5 / 8) ∪ S = Metric.closedBall (0 : ℂ) (3 / 4) := by
      ext u; simp only [Set.mem_union, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, S, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨_, h⟩)
        · linarith only [h]
        · exact h
      · intro h
        by_cases hlt : ‖u‖ < 5 / 8
        · exact Or.inl hlt
        · exact Or.inr ⟨not_lt.mp hlt, h⟩
    have hm := measure_union (μ := volume) hdisj hS_meas
    rw [hunion] at hm
    have hto := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (measure_ball_lt_top (μ := volume)).ne hS_fin,
        Complex.volume_closedBall, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal] at hto
    change (3 / 4 : ℝ) ^ 2 * Real.pi = (5 / 8 : ℝ) ^ 2 * Real.pi + (volume S).toReal at hto
    linarith only [hto, Real.pi_pos]
  have h1 : ∫ u in S, (1 : ℝ) ≤ ∫ u in S, phiAnnRaw u :=
    setIntegral_mono_on (integrableOn_const hS_fin) integrable_phiAnnRaw.integrableOn hS_meas fun u hu => by
      rw [phiAnnRaw_one_on hu.1 hu.2]
  have h2 : ∫ u in S, phiAnnRaw u ≤ ∫ u : ℂ, phiAnnRaw u :=
    setIntegral_le_integral integrable_phiAnnRaw (Eventually.of_forall phiAnnRaw_nonneg)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h1
  dsimp [zAnn]; linarith only [hS_vol, h1, h2]

/-- Unit-scale smooth radial probability density supported on `1/2 ≤ ‖u‖ ≤ 1`. -/
noncomputable def phiAnn (u : ℂ) : ℝ := phiAnnRaw u / zAnn

/-- Radial profile of `phiAnn`. -/
noncomputable def phiAnnRad (s : ℝ) : ℝ := phiAnnRadRaw s / zAnn

lemma phiAnn_eq_rad (u : ℂ) : phiAnn u = phiAnnRad ‖u‖ := by
  dsimp [phiAnn, phiAnnRad]; rw [phiAnnRaw_eq_rad]

lemma contDiff_phiAnn : ContDiff ℝ smTop phiAnn := contDiff_phiAnnRaw.div_const _

lemma contDiff_phiAnnRad : ContDiff ℝ smTop phiAnnRad := contDiff_phiAnnRadRaw.div_const _

lemma phiAnn_nonneg (u : ℂ) : 0 ≤ phiAnn u := div_nonneg (phiAnnRaw_nonneg u) zAnn_pos.le

lemma phiAnnRad_nonneg (s : ℝ) : 0 ≤ phiAnnRad s := div_nonneg (phiAnnRadRaw_nonneg s) zAnn_pos.le

lemma phiAnn_zero_of_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : phiAnn u = 0 := by
  dsimp [phiAnn]; rw [phiAnnRaw_zero_of_le hu, zero_div]

lemma phiAnn_zero_of_ge {u : ℂ} (hu : 1 ≤ ‖u‖) : phiAnn u = 0 := by
  dsimp [phiAnn]; rw [phiAnnRaw_zero_of_ge hu, zero_div]

lemma phiAnnRad_zero_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) : phiAnnRad s = 0 := by
  dsimp [phiAnnRad]; rw [phiAnnRadRaw_zero_of_le hs0 hs, zero_div]

lemma phiAnnRad_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : phiAnnRad s = 0 := by
  dsimp [phiAnnRad]; rw [phiAnnRadRaw_zero_of_ge hs, zero_div]

lemma hasCompactSupport_phiAnn : HasCompactSupport phiAnn :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun u hu => by
    by_contra hn
    exact hu (phiAnn_zero_of_ge (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hn)).le)

lemma integrable_phiAnn : Integrable phiAnn :=
  contDiff_phiAnn.continuous.integrable_of_hasCompactSupport hasCompactSupport_phiAnn

lemma integral_phiAnn : ∫ u : ℂ, phiAnn u = 1 := by
  dsimp [phiAnn]; rw [integral_div, show ∫ u : ℂ, phiAnnRaw u = zAnn from rfl, div_self zAnn_pos.ne']

/-- Polar integral identity `2 π ∫_0^1 s phiAnnRad s ds = 1`. -/
lemma polar_integral_phiAnnRad :
    2 * Real.pi * ∫ s in (0 : ℝ)..1, s * phiAnnRad s = 1 := by
  have hpol := Complex.integral_comp_polarCoord_symm (f := phiAnn)
  rw [integral_phiAnn] at hpol
  let B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hsub : B ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hrew : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • phiAnn (Complex.polarCoord.symm p))
      (Set.indicator B fun p => p.1 * phiAnnRad p.1) polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
    by_cases hmem : p ∈ B
    · dsimp only; rw [Set.indicator_of_mem hmem, smul_eq_mul, phiAnn_eq_rad, hn]
    · have hgt1 : 1 < p.1 := by
        by_contra hle; push Not at hle; exact hmem ⟨⟨hp1, hle⟩, hp.2⟩
      dsimp only; rw [Set.indicator_of_notMem hmem, phiAnn_zero_of_ge (by linarith only [hn, hgt1]), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew,
      setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
      Set.inter_eq_right.mpr hsub] at hpol
  have hprod : ∫ p in B, p.1 * phiAnnRad p.1 =
      (∫ s in Set.Ioc (0 : ℝ) 1, s * phiAnnRad s) * (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using
      MeasureTheory.setIntegral_prod_mul (f := fun s : ℝ => s * phiAnnRad s) (g := fun _ : ℝ => (1 : ℝ))
        (Set.Ioc (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi)
  have hθ : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  rw [hprod, hθ, ← intervalIntegral.integral_of_le zero_le_one] at hpol
  linarith only [hpol]

/-- Cumulative radial mass `a0Unit t = 2 π ∫_0^t s phiAnnRad s ds`. -/
noncomputable def a0Unit (t : ℝ) : ℝ :=
  2 * Real.pi * ∫ s in (0 : ℝ)..t, s * phiAnnRad s

lemma hasDerivAt_a0Unit (t : ℝ) :
    HasDerivAt a0Unit (2 * Real.pi * (t * phiAnnRad t)) t := by
  have hc : Continuous (fun s : ℝ => s * phiAnnRad s) :=
    continuous_id.mul contDiff_phiAnnRad.continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  exact hd.const_mul (2 * Real.pi)

lemma contDiff_a0Unit : ContDiff ℝ smTop a0Unit := by
  have hnat : ∀ n : ℕ, ContDiff ℝ n a0Unit := by
    intro n; induction n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_a0Unit t).continuousAt)
    | succ k _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_a0Unit t).differentiableAt, ?_, ?_⟩
      · exact by simp
      · have hd : deriv a0Unit = fun t : ℝ => 2 * Real.pi * (t * phiAnnRad t) :=
          funext fun t => (hasDerivAt_a0Unit t).deriv
        rw [hd]
        exact (contDiff_const.mul (contDiff_id.mul contDiff_phiAnnRad)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  exact contDiff_infty.mpr hnat

lemma a0Unit_zero_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : a0Unit t = 0 := by
  dsimp [a0Unit]
  have hzero : ∫ s in (0 : ℝ)..t, s * phiAnnRad s = 0 := by
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    rw [phiAnnRad_zero_of_le hs.1.le (hs.2.trans ht), mul_zero]
  rw [hzero, mul_zero]

lemma a0Unit_one_of_ge {t : ℝ} (ht : 1 ≤ t) : a0Unit t = 1 := by
  dsimp [a0Unit]
  have hc : Continuous (fun s : ℝ => s * phiAnnRad s) := continuous_id.mul contDiff_phiAnnRad.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t)]
  have htail : ∫ s in (1 : ℝ)..t, s * phiAnnRad s = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    rw [phiAnnRad_zero_of_ge hs.1.le, mul_zero]
  rw [htail, add_zero]; exact polar_integral_phiAnnRad

lemma a0Unit_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) : a0Unit t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · dsimp [a0Unit]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht0 fun s hs => mul_nonneg hs.1 (phiAnnRad_nonneg s))
  · by_cases h1 : 1 ≤ t
    · rw [a0Unit_one_of_ge h1]
    · push Not at h1
      have hc : Continuous (fun s : ℝ => s * phiAnnRad s) := continuous_id.mul contDiff_phiAnnRad.continuous
      have hsub := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t 1)
      have hnn : 0 ≤ ∫ s in t..1, s * phiAnnRad s :=
        intervalIntegral.integral_nonneg h1.le fun s hs => mul_nonneg (ht0.trans hs.1) (phiAnnRad_nonneg s)
      have htot := polar_integral_phiAnnRad
      dsimp [a0Unit]
      nlinarith only [hsub, hnn, htot, Real.pi_pos]

/-- Unnormalized smooth disc bump on `ℂ` supported on `‖u‖ ≤ 1`. -/
noncomputable def phiDiscRaw (u : ℂ) : ℝ := radCut (1 / 2) 1 u

lemma contDiff_phiDiscRaw : ContDiff ℝ smTop phiDiscRaw := contDiff_radCut (1 / 2) 1

lemma phiDiscRaw_nonneg (u : ℂ) : 0 ≤ phiDiscRaw u := (radCut_mem_Icc _ _ u).1

lemma phiDiscRaw_zero_of_ge {u : ℂ} (hu : 1 ≤ ‖u‖) : phiDiscRaw u = 0 :=
  radCut_zero_of_ge (by norm_num) (by norm_num) hu

lemma hasCompactSupport_phiDiscRaw : HasCompactSupport phiDiscRaw :=
  hasCompactSupport_radCut (by norm_num) (by norm_num)

lemma integrable_phiDiscRaw : Integrable phiDiscRaw :=
  contDiff_phiDiscRaw.continuous.integrable_of_hasCompactSupport hasCompactSupport_phiDiscRaw

/-- Normalization constant for `phiDisc`. -/
noncomputable def zDisc : ℝ := ∫ u : ℂ, phiDiscRaw u

lemma zDisc_pos : 0 < zDisc := by
  have h1 : ∫ u in Metric.closedBall (0 : ℂ) (1 / 2), (1 : ℝ) ≤
      ∫ u in Metric.closedBall (0 : ℂ) (1 / 2), phiDiscRaw u :=
    setIntegral_mono_on (integrableOn_const (μ := volume) (measure_closedBall_lt_top (μ := volume)).ne) integrable_phiDiscRaw.integrableOn
      measurableSet_closedBall fun u hu => by
        rw [phiDiscRaw, radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_closedBall] using hu)]
  have h2 : ∫ u in Metric.closedBall (0 : ℂ) (1 / 2), phiDiscRaw u ≤ ∫ u : ℂ, phiDiscRaw u :=
    setIntegral_le_integral integrable_phiDiscRaw (Eventually.of_forall phiDiscRaw_nonneg)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Complex.volume_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal] at h1
  change (1 / 2 : ℝ) ^ 2 * Real.pi ≤ _ at h1
  dsimp [zDisc]; linarith only [h1, h2, Real.pi_pos]

/-- Unit-scale smooth disc probability density supported on `‖u‖ ≤ 1`. -/
noncomputable def phiDisc (u : ℂ) : ℝ := phiDiscRaw u / zDisc

lemma contDiff_phiDisc : ContDiff ℝ smTop phiDisc := contDiff_phiDiscRaw.div_const _

lemma phiDisc_nonneg (u : ℂ) : 0 ≤ phiDisc u := div_nonneg (phiDiscRaw_nonneg u) zDisc_pos.le

lemma phiDisc_zero_of_ge {u : ℂ} (hu : 1 ≤ ‖u‖) : phiDisc u = 0 := by
  dsimp [phiDisc]; rw [phiDiscRaw_zero_of_ge hu, zero_div]

lemma hasCompactSupport_phiDisc : HasCompactSupport phiDisc :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun u hu => by
    by_contra hn
    exact hu (phiDisc_zero_of_ge (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hn)).le)

lemma integrable_phiDisc : Integrable phiDisc :=
  contDiff_phiDisc.continuous.integrable_of_hasCompactSupport hasCompactSupport_phiDisc

lemma integral_phiDisc : ∫ u : ℂ, phiDisc u = 1 := by
  dsimp [phiDisc]; rw [integral_div, show ∫ u : ℂ, phiDiscRaw u = zDisc from rfl, div_self zDisc_pos.ne']

/-- Uniform `C^3` bound on a compactly-supported smooth function `f : ℂ → ℝ` with support in `closedBall 0 R`. -/
lemma exists_c3_bounds_of_support {f : ℂ → ℝ} {R : ℝ} (hcd : ContDiff ℝ smTop f)
    (hsupp : ∀ u : ℂ, R < ‖u‖ → f u = 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℂ,
      |f u| ≤ M ∧
      |dx f u| ≤ M ∧ |dy f u| ≤ M ∧
      |dx (dx f) u| ≤ M ∧ |dx (dy f) u| ≤ M ∧ |dy (dx f) u| ≤ M ∧ |dy (dy f) u| ≤ M ∧
      |dx (dx (dx f)) u| ≤ M ∧ |dx (dx (dy f)) u| ≤ M ∧ |dx (dy (dx f)) u| ≤ M ∧ |dx (dy (dy f)) u| ≤ M ∧
      |dy (dx (dx f)) u| ≤ M ∧ |dy (dx (dy f)) u| ≤ M ∧ |dy (dy (dx f)) u| ≤ M ∧ |dy (dy (dy f)) u| ≤ M := by
  have hzero_d : ∀ g : ℂ → ℝ, (∀ u, R < ‖u‖ → g u = 0) →
      (∀ u, R < ‖u‖ → dx g u = 0) ∧ (∀ u, R < ‖u‖ → dy g u = 0) := fun g hg => by
    have hev : ∀ u, R < ‖u‖ → g =ᶠ[𝓝 u] 0 := fun u hu =>
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hu) hg
    exact ⟨fun u hu => dx_zero_of_ev_zero (hev u hu), fun u hu => dy_zero_of_ev_zero (hev u hu)⟩
  have h1 := hzero_d f hsupp
  have h2x := hzero_d (dx f) h1.1
  have h2y := hzero_d (dy f) h1.2
  have h3xx := hzero_d (dx (dx f)) h2x.1
  have h3xy := hzero_d (dx (dy f)) h2y.1
  have h3yx := hzero_d (dy (dx f)) h2x.2
  have h3yy := hzero_d (dy (dy f)) h2y.2
  have hbd : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → (∀ u, R < ‖u‖ → g u = 0) → ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |g u| ≤ M := by
    intro g hg_cd hg0
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg_cd.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : ‖u‖ ≤ R
    · have := hM u (by simpa [Metric.mem_closedBall] using hu)
      rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · rw [hg0 u (not_le.mp hu), abs_zero]; exact le_max_right _ _
  have hfx := contDiff_dx hcd
  have hfy := contDiff_dy hcd
  obtain ⟨M0, hM0nn, hM0⟩ := hbd f hcd hsupp
  obtain ⟨Mx, hMxnn, hMx⟩ := hbd (dx f) hfx h1.1
  obtain ⟨My, hMynn, hMy⟩ := hbd (dy f) hfy h1.2
  obtain ⟨Mxx, hMxxnn, hMxx⟩ := hbd (dx (dx f)) (contDiff_dx hfx) h2x.1
  obtain ⟨Mxy, hMxynn, hMxy⟩ := hbd (dx (dy f)) (contDiff_dx hfy) h2y.1
  obtain ⟨Myx, hMyxnn, hMyx⟩ := hbd (dy (dx f)) (contDiff_dy hfx) h2x.2
  obtain ⟨Myy, hMyynn, hMyy⟩ := hbd (dy (dy f)) (contDiff_dy hfy) h2y.2
  obtain ⟨Mxxx, hMxxxnn, hMxxx⟩ := hbd (dx (dx (dx f))) (contDiff_dx (contDiff_dx hfx)) h3xx.1
  obtain ⟨Mxxy, hMxxynn, hMxxy⟩ := hbd (dx (dx (dy f))) (contDiff_dx (contDiff_dx hfy)) h3xy.1
  obtain ⟨Mxyx, hMxyxnn, hMxyx⟩ := hbd (dx (dy (dx f))) (contDiff_dx (contDiff_dy hfx)) h3yx.1
  obtain ⟨Mxyy, hMxyynn, hMxyy⟩ := hbd (dx (dy (dy f))) (contDiff_dx (contDiff_dy hfy)) h3yy.1
  obtain ⟨Myxx, hMyxxnn, hMyxx⟩ := hbd (dy (dx (dx f))) (contDiff_dy (contDiff_dx hfx)) h3xx.2
  obtain ⟨Myxy, hMyxynn, hMyxy⟩ := hbd (dy (dx (dy f))) (contDiff_dy (contDiff_dx hfy)) h3xy.2
  obtain ⟨Myyx, hMyyxnn, hMyyx⟩ := hbd (dy (dy (dx f))) (contDiff_dy (contDiff_dy hfx)) h3yx.2
  obtain ⟨Myyy, hMyyynn, hMyyy⟩ := hbd (dy (dy (dy f))) (contDiff_dy (contDiff_dy hfy)) h3yy.2
  let M : ℝ := 1 + M0 + Mx + My + Mxx + Mxy + Myx + Myy + Mxxx + Mxxy + Mxyx + Mxyy + Myxx + Myxy + Myyx + Myyy
  have hMge1 : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨M, hMge1, fun u => ?_⟩
  refine ⟨by have := hM0 u; dsimp [M]; linarith,
    by have := hMx u; dsimp [M]; linarith, by have := hMy u; dsimp [M]; linarith,
    by have := hMxx u; dsimp [M]; linarith, by have := hMxy u; dsimp [M]; linarith,
    by have := hMyx u; dsimp [M]; linarith, by have := hMyy u; dsimp [M]; linarith,
    by have := hMxxx u; dsimp [M]; linarith, by have := hMxxy u; dsimp [M]; linarith,
    by have := hMxyx u; dsimp [M]; linarith, by have := hMxyy u; dsimp [M]; linarith,
    by have := hMyxx u; dsimp [M]; linarith, by have := hMyxy u; dsimp [M]; linarith,
    by have := hMyyx u; dsimp [M]; linarith, by have := hMyyy u; dsimp [M]; linarith⟩

/-- Rescaled annular probability density `p(x) = d⁻² phiAnn((x - z)/d)`. -/
noncomputable def pDens (z : ℂ) (d : ℝ) (x : ℂ) : ℝ :=
  phiAnn ((x - z) / (d : ℂ)) / d ^ 2

/-- Rescaled far-disc probability density `ξ(x) = r_far⁻² phiDisc((x - z_far)/r_far)`. -/
noncomputable def xiDens (z_far : ℂ) (r_far : ℝ) (x : ℂ) : ℝ :=
  phiDisc ((x - z_far) / (r_far : ℂ)) / r_far ^ 2

lemma contDiff_pDens (z : ℂ) (d : ℝ) : ContDiff ℝ smTop (pDens z d) :=
  (contDiff_phiAnn.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _

lemma contDiff_xiDens (z_far : ℂ) (r_far : ℝ) : ContDiff ℝ smTop (xiDens z_far r_far) :=
  (contDiff_phiDisc.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _

lemma pDens_nonneg (z : ℂ) (d : ℝ) (x : ℂ) : 0 ≤ pDens z d x :=
  div_nonneg (phiAnn_nonneg _) (sq_nonneg d)

lemma xiDens_nonneg (z_far : ℂ) (r_far : ℝ) (x : ℂ) : 0 ≤ xiDens z_far r_far x :=
  div_nonneg (phiDisc_nonneg _) (sq_nonneg r_far)

lemma pDens_zero_of_le {z : ℂ} {d : ℝ} (hd : 0 < d) {x : ℂ} (hx : ‖x - z‖ ≤ d / 2) : pDens z d x = 0 := by
  dsimp [pDens]
  have h1 : ‖(x - z) / (d : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_of_nonneg hd.le, div_le_iff₀ hd]; linarith only [hx]
  rw [phiAnn_zero_of_le h1, zero_div]

lemma pDens_zero_of_ge {z : ℂ} {d : ℝ} (hd : 0 < d) {x : ℂ} (hx : d ≤ ‖x - z‖) : pDens z d x = 0 := by
  dsimp [pDens]
  have h1 : 1 ≤ ‖(x - z) / (d : ℂ)‖ := by
    rw [norm_div, Complex.norm_of_nonneg hd.le, one_le_div hd]; exact hx
  rw [phiAnn_zero_of_ge h1, zero_div]

lemma xiDens_zero_of_ge {z_far : ℂ} {r_far : ℝ} (hr : 0 < r_far) {x : ℂ} (hx : r_far ≤ ‖x - z_far‖) :
    xiDens z_far r_far x = 0 := by
  dsimp [xiDens]
  have h1 : 1 ≤ ‖(x - z_far) / (r_far : ℂ)‖ := by
    rw [norm_div, Complex.norm_of_nonneg hr.le, one_le_div hr]; exact hx
  rw [phiDisc_zero_of_ge h1, zero_div]

lemma hasCompactSupport_pDens {z : ℂ} {d : ℝ} (hd : 0 < d) : HasCompactSupport (pDens z d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z d) fun x hx => by
    by_contra hn
    exact hx (pDens_zero_of_ge hd (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn)).le)

lemma hasCompactSupport_xiDens {z_far : ℂ} {r_far : ℝ} (hr : 0 < r_far) : HasCompactSupport (xiDens z_far r_far) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z_far r_far) fun x hx => by
    by_contra hn
    exact hx (xiDens_zero_of_ge hr (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn)).le)

lemma integral_rescale_complex (f : ℂ → ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ x : ℂ, f ((x - z) / (r : ℂ)) / r ^ 2 = ∫ u : ℂ, f u := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun y : ℂ => f (y / (r : ℂ)) / r ^ 2) (-z)
  have hsh : (∫ x : ℂ, f ((x - z) / (r : ℂ)) / r ^ 2) = ∫ y : ℂ, f (y / (r : ℂ)) / r ^ 2 := by
    simpa [sub_eq_add_neg] using hshift
  rw [hsh]
  have hmul : (fun y : ℂ => f (y / (r : ℂ)) / r ^ 2) = fun y : ℂ => f (r⁻¹ • y) / r ^ 2 :=
    funext fun y => by congr 2; rw [div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv, mul_comm]
  rw [hmul, integral_div]
  have hsc := Measure.integral_comp_smul (μ := volume) (f := f) (R := r⁻¹)
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_pos (pow_pos hr 2), smul_eq_mul] at hsc
  rw [hsc]; field_simp [hr.ne']

lemma integral_pDens (z : ℂ) {d : ℝ} (hd : 0 < d) : ∫ x : ℂ, pDens z d x = 1 :=
  (integral_rescale_complex phiAnn z hd).trans integral_phiAnn

lemma integral_xiDens (z_far : ℂ) {r_far : ℝ} (hr : 0 < r_far) : ∫ x : ℂ, xiDens z_far r_far x = 1 :=
  (integral_rescale_complex phiDisc z_far hr).trans integral_phiDisc

/-- Smooth flux 1-form `α_m = (alpha1, alpha2) = m a0Unit(‖x - z‖ / d) d(arg(x - z))`. -/
noncomputable def alpha1 (z : ℂ) (d m : ℝ) (x : ℂ) : ℝ :=
  m * a0Unit (‖x - z‖ / d) * etaX z x

noncomputable def alpha2 (z : ℂ) (d m : ℝ) (x : ℂ) : ℝ :=
  m * a0Unit (‖x - z‖ / d) * etaY z x

lemma alpha_zero_of_le {z : ℂ} {d m : ℝ} (hd : 0 < d) {x : ℂ} (hx : ‖x - z‖ ≤ d / 2) :
    alpha1 z d m x = 0 ∧ alpha2 z d m x = 0 := by
  have h1 : ‖x - z‖ / d ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith only [hx]
  have ha0 := a0Unit_zero_of_le (div_nonneg (norm_nonneg _) hd.le) h1
  simp [alpha1, alpha2, ha0]

lemma alpha_eq_eta_of_ge {z : ℂ} {d m : ℝ} (hd : 0 < d) {x : ℂ} (hx : d ≤ ‖x - z‖) :
    alpha1 z d m x = m * etaX z x ∧ alpha2 z d m x = m * etaY z x := by
  have h1 : 1 ≤ ‖x - z‖ / d := (one_le_div hd).mpr hx
  have ha1 := a0Unit_one_of_ge h1
  simp [alpha1, alpha2, ha1]

lemma contDiff_a0Unit_norm (z : ℂ) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ smTop (fun x : ℂ => a0Unit (‖x - z‖ / d)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hlt : ‖x - z‖ < d / 2
  · have hev : (fun w : ℂ => a0Unit (‖w - z‖ / d)) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
        fun w hw => a0Unit_zero_of_le (div_nonneg (norm_nonneg _) hd.le)
          (by rw [div_le_iff₀ hd]; linarith only [show ‖w - z‖ < d / 2 from hw])
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x - z ≠ 0 := by
      intro h; rw [h, norm_zero] at hlt; linarith only [hlt, hd]
    have hns : ContDiffAt ℝ smTop (fun w : ℂ => ‖w - z‖) x := by
      have hsq : ContDiff ℝ smTop (fun w : ℂ => (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) :=
        ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
          ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
      have hpos : (x.re - z.re) ^ 2 + (x.im - z.im) ^ 2 ≠ 0 := by
        have : (x.re - z.re) ^ 2 + (x.im - z.im) ^ 2 = ‖x - z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [this]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      have heq : (fun w : ℂ => ‖w - z‖) = fun w => Real.sqrt ((w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) :=
        funext fun w => by
          rw [show (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 = ‖w - z‖ ^ 2 by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq], Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact (Real.contDiffAt_sqrt hpos).comp x hsq.contDiffAt
    exact contDiff_a0Unit.contDiffAt.comp x (hns.div_const d)

lemma contDiff_alpha {z : ℂ} {d m : ℝ} (hd : 0 < d) :
    ContDiff ℝ smTop (alpha1 z d m) ∧ ContDiff ℝ smTop (alpha2 z d m) := by
  have ha_cd := contDiff_a0Unit_norm z hd
  have hmake : ∀ f : ℂ → ℝ, (∀ x, x ≠ z → ContDiffAt ℝ smTop f x) →
      ContDiff ℝ smTop (fun x => m * a0Unit (‖x - z‖ / d) * f x) := fun f hf =>
    contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hlt : ‖x - z‖ < d / 2
      · have hev : (fun w => m * a0Unit (‖w - z‖ / d) * f w) =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
            fun w hw => by
              have hw' : ‖w - z‖ < d / 2 := hw
              have ha0 := a0Unit_zero_of_le (t := ‖w - z‖ / d) (div_nonneg (norm_nonneg _) hd.le)
                (by rw [div_le_iff₀ hd]; linarith only [hw'])
              dsimp only; rw [ha0, mul_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hne : x ≠ z := fun h => by rw [h, sub_self, norm_zero] at hlt; linarith only [hlt, hd]
        exact (contDiffAt_const.mul ha_cd.contDiffAt).mul (hf x hne)
  have hns : ContDiff ℝ smTop (fun w : ℂ => ‖w - z‖ ^ 2) := by
    have : (fun w : ℂ => ‖w - z‖ ^ 2) = fun w => (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 :=
      funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [this]
    exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  refine ⟨hmake (etaX z) fun x hne => ?_, hmake (etaY z) fun x hne => ?_⟩
  · exact (Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt.div hns.contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  · exact (Complex.reCLM.contDiff.sub contDiff_const).contDiffAt.div hns.contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

/-- Exact curl identity `curl α_m = 2 π m pDens z d`. -/
lemma curl_alpha_eq (z : ℂ) {d m : ℝ} (hd : 0 < d) (x : ℂ) :
    dx (alpha2 z d m) x - dy (alpha1 z d m) x = 2 * Real.pi * m * pDens z d x := by
  by_cases hlt : ‖x - z‖ < d / 2
  · have hopen : IsOpen {w : ℂ | ‖w - z‖ < d / 2} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hev1 : alpha1 z d m =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun w hw => (alpha_zero_of_le hd (show ‖w - z‖ < d / 2 from hw).le).1
    have hev2 : alpha2 z d m =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun w hw => (alpha_zero_of_le hd (show ‖w - z‖ < d / 2 from hw).le).2
    rw [dx_zero_of_ev_zero hev2, dy_zero_of_ev_zero hev1, pDens_zero_of_le hd hlt.le]; ring
  · have hne : x ≠ z := fun h => by rw [h, sub_self, norm_zero] at hlt; linarith only [hlt, hd]
    have hr_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hns : ∀ w : ℂ, ‖w - z‖ ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hnr_pos : 0 < (x.re - z.re) ^ 2 + (x.im - z.im) ^ 2 := by rw [← hns x]; exact pow_pos hr_pos 2
    have hdx_r : HasDerivAt (fun t : ℝ => ‖x + (t : ℂ) - z‖) ((x.re - z.re) / ‖x - z‖) 0 := by
      have heq : (fun t : ℝ => ‖x + (t : ℂ) - z‖) =
          fun t => Real.sqrt ((x.re - z.re + t) ^ 2 + (x.im - z.im) ^ 2) := funext fun t => by
        rw [← Real.sqrt_sq (norm_nonneg _), hns]; simp [add_sub_right_comm]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => (x.re - z.re + t) ^ 2 + (x.im - z.im) ^ 2) (2 * (x.re - z.re)) 0 := by
        have ht : HasDerivAt (fun t : ℝ => x.re - z.re + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact ((ht.pow 2).add_const _).congr_deriv (by ring)
      have h2 := h1.sqrt (by simpa using hnr_pos.ne')
      refine h2.congr_deriv ?_
      have hsq : Real.sqrt ((x.re - z.re + 0) ^ 2 + (x.im - z.im) ^ 2) = ‖x - z‖ := by
        simp only [add_zero]; rw [← hns x, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq]; field_simp [hr_pos.ne']
    have hdy_r : HasDerivAt (fun t : ℝ => ‖x + Complex.I * (t : ℂ) - z‖) ((x.im - z.im) / ‖x - z‖) 0 := by
      have heq : (fun t : ℝ => ‖x + Complex.I * (t : ℂ) - z‖) =
          fun t => Real.sqrt ((x.re - z.re) ^ 2 + (x.im - z.im + t) ^ 2) := funext fun t => by
        rw [← Real.sqrt_sq (norm_nonneg _), hns]; simp [add_sub_right_comm]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => (x.re - z.re) ^ 2 + (x.im - z.im + t) ^ 2) (2 * (x.im - z.im)) 0 := by
        have ht : HasDerivAt (fun t : ℝ => x.im - z.im + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact ((ht.pow 2).const_add _).congr_deriv (by ring)
      have h2 := h1.sqrt (by simpa using hnr_pos.ne')
      refine h2.congr_deriv ?_
      have hsq : Real.sqrt ((x.re - z.re) ^ 2 + (x.im - z.im + 0) ^ 2) = ‖x - z‖ := by
        simp only [add_zero]; rw [← hns x, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq]; field_simp [hr_pos.ne']
    have h0x : ‖x + ((0 : ℝ) : ℂ) - z‖ / d = ‖x - z‖ / d := by simp only [Complex.ofReal_zero, add_zero]
    have h0y : ‖x + Complex.I * ((0 : ℝ) : ℂ) - z‖ / d = ‖x - z‖ / d := by simp only [Complex.ofReal_zero, mul_zero, add_zero]
    have hdx_a0 := HasDerivAt.comp (0 : ℝ) (h0x.symm ▸ hasDerivAt_a0Unit (‖x - z‖ / d)) (hdx_r.div_const d)
    have hdy_a0 := HasDerivAt.comp (0 : ℝ) (h0y.symm ▸ hasDerivAt_a0Unit (‖x - z‖ / d)) (hdy_r.div_const d)
    have hns_cd : ContDiff ℝ smTop (fun w : ℂ => ‖w - z‖ ^ 2) := by
      have : (fun w : ℂ => ‖w - z‖ ^ 2) = fun w => (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := funext hns
      rw [this]
      exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    have hetaX_cd : ContDiffAt ℝ smTop (etaX z) x :=
      (Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt.div hns_cd.contDiffAt (pow_ne_zero 2 hr_pos.ne')
    have hetaY_cd : ContDiffAt ℝ smTop (etaY z) x :=
      (Complex.reCLM.contDiff.sub contDiff_const).contDiffAt.div hns_cd.contDiffAt (pow_ne_zero 2 hr_pos.ne')
    have hdx_eY : HasDerivAt (fun t : ℝ => etaY z (x + (t : ℂ))) (dx (etaY z) x) 0 :=
      (hasDerivAt_x_comp (hetaY_cd.differentiableAt smTop_ne_zero)).congr_deriv (dx_eq_fderiv (hetaY_cd.differentiableAt smTop_ne_zero)).symm
    have hdy_eX : HasDerivAt (fun t : ℝ => etaX z (x + Complex.I * (t : ℂ))) (dy (etaX z) x) 0 :=
      (hasDerivAt_y_comp (hetaX_cd.differentiableAt smTop_ne_zero)).congr_deriv (dy_eq_fderiv (hetaX_cd.differentiableAt smTop_ne_zero)).symm
    have hdx2 : dx (alpha2 z d m) x =
        m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.re - z.re) / ‖x - z‖ / d)) * etaY z x +
        m * a0Unit (‖x - z‖ / d) * dx (etaY z) x := by
      have hfn : (fun t : ℝ => alpha2 z d m (x + (t : ℂ))) =
          (fun t : ℝ => m * a0Unit (‖x + (t : ℂ) - z‖ / d)) * (fun t : ℝ => etaY z (x + (t : ℂ))) := rfl
      change deriv (fun t : ℝ => alpha2 z d m (x + (t : ℂ))) 0 = _
      rw [hfn]
      have hd_prod := (hdx_a0.const_mul m).mul hdx_eY
      exact hd_prod.deriv.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, add_zero])
    have hdy1 : dy (alpha1 z d m) x =
        m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.im - z.im) / ‖x - z‖ / d)) * etaX z x +
        m * a0Unit (‖x - z‖ / d) * dy (etaX z) x := by
      have hfn : (fun t : ℝ => alpha1 z d m (x + Complex.I * (t : ℂ))) =
          (fun t : ℝ => m * a0Unit (‖x + Complex.I * (t : ℂ) - z‖ / d)) * (fun t : ℝ => etaX z (x + Complex.I * (t : ℂ))) := rfl
      change deriv (fun t : ℝ => alpha1 z d m (x + Complex.I * (t : ℂ))) 0 = _
      rw [hfn]
      have hd_prod := (hdy_a0.const_mul m).mul hdy_eX
      exact hd_prod.deriv.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero])
    have hcurl_eta : dx (etaY z) x - dy (etaX z) x = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (x.re - z.re + t) ^ 2 + (x.im - z.im) ^ 2) (2 * (x.re - z.re)) 0 := by
        have ht : HasDerivAt (fun t : ℝ => x.re - z.re + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact ((ht.pow 2).add_const _).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => (x.re - z.re) ^ 2 + (x.im - z.im + t) ^ 2) (2 * (x.im - z.im)) 0 := by
        have ht : HasDerivAt (fun t : ℝ => x.im - z.im + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact ((ht.pow 2).const_add _).congr_deriv (by ring)
      have hdxY : dx (etaY z) x = (((x.re - z.re) ^ 2 + (x.im - z.im) ^ 2) - 2 * (x.re - z.re) ^ 2) /
          ((x.re - z.re) ^ 2 + (x.im - z.im) ^ 2) ^ 2 := by
        have heq : (fun t : ℝ => etaY z (x + (t : ℂ))) =
            fun t => (x.re - z.re + t) / ((x.re - z.re + t) ^ 2 + (x.im - z.im) ^ 2) := funext fun t => by
          dsimp [etaY]; rw [hns]; simp [add_sub_right_comm]
        have hnum : HasDerivAt (fun t : ℝ => x.re - z.re + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        dsimp [dx]; rw [heq]; exact (hnum.div h1 (by simpa using hnr_pos.ne')).deriv.trans (by simp; ring)
      have hdyX : dy (etaX z) x = (-((x.re - z.re) ^ 2 + (x.im - z.im) ^ 2) + 2 * (x.im - z.im) ^ 2) /
          ((x.re - z.re) ^ 2 + (x.im - z.im) ^ 2) ^ 2 := by
        have heq : (fun t : ℝ => etaX z (x + Complex.I * (t : ℂ))) =
            fun t => -(x.im - z.im + t) / ((x.re - z.re) ^ 2 + (x.im - z.im + t) ^ 2) := funext fun t => by
          dsimp [etaX]; rw [hns]; simp [add_sub_right_comm]
        have hnum : HasDerivAt (fun t : ℝ => -(x.im - z.im + t)) (-1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add _).neg.congr_deriv (by ring)
        dsimp [dy]; rw [heq]; exact (hnum.div h2 (by simpa using hnr_pos.ne')).deriv.trans (by simp; ring)
      rw [hdxY, hdyX]; ring
    have hpr : pDens z d x = phiAnnRad (‖x - z‖ / d) / d ^ 2 := by
      dsimp [pDens]; rw [phiAnn_eq_rad, norm_div, Complex.norm_of_nonneg hd.le]
    rw [hdx2, hdy1, hpr]
    dsimp [etaX, etaY]
    have hsq := hns x
    have h1 : (x.re - z.re) * (x.re - z.re) + (x.im - z.im) * (x.im - z.im) = ‖x - z‖ ^ 2 := by linarith only [hsq]
    have hc0 : m * a0Unit (‖x - z‖ / d) * dx (etaY z) x - m * a0Unit (‖x - z‖ / d) * dy (etaX z) x = 0 := by
      calc _ = m * a0Unit (‖x - z‖ / d) * (dx (etaY z) x - dy (etaX z) x) := by ring
        _ = 0 := by rw [hcurl_eta, mul_zero]
    have hmain : m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.re - z.re) / ‖x - z‖ / d)) *
          ((x.re - z.re) / ‖x - z‖ ^ 2) -
        m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.im - z.im) / ‖x - z‖ / d)) *
          (-(x.im - z.im) / ‖x - z‖ ^ 2) =
        2 * Real.pi * m * (phiAnnRad (‖x - z‖ / d) / d ^ 2) := by
      have hfac : m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.re - z.re) / ‖x - z‖ / d)) *
            ((x.re - z.re) / ‖x - z‖ ^ 2) -
          m * (2 * Real.pi * ((‖x - z‖ / d) * phiAnnRad (‖x - z‖ / d)) * ((x.im - z.im) / ‖x - z‖ / d)) *
            (-(x.im - z.im) / ‖x - z‖ ^ 2) =
          2 * Real.pi * m * (phiAnnRad (‖x - z‖ / d) / d ^ 2) *
            (((x.re - z.re) * (x.re - z.re) + (x.im - z.im) * (x.im - z.im)) / ‖x - z‖ ^ 2) := by
        field_simp [hd.ne', hr_pos.ne']; ring
      rw [hfac, h1, div_self (pow_ne_zero 2 hr_pos.ne'), mul_one]
    linarith only [hc0, hmain]

end GeoSampleMI1
