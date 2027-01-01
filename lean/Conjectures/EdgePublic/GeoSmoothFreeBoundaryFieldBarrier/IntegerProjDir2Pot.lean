import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TransverseExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridPotentialBuild
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Ext

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom IntReg Transverse TorusH Mollify

private lemma qmp_comp {Ω : Set ℂ} {D : WeightData Ω} (i : Fin 3) {μ : Measure ℂ}
    (hle : μ.map (Prod.mk i) ≤ μtot D) :
    QuasiMeasurePreserving (Prod.mk i) μ (μtot D) :=
  ⟨measurable_prodMk_left.aemeasurable, hle.absolutelyContinuous⟩

private lemma comp_le_μtot {Ω : Set ℂ} {D : WeightData Ω} (i : Fin 3) :
    (match i with | 0 => μχ D | 1 => μw D | 2 => μw D).map (Prod.mk i) ≤ μtot D := by
  fin_cases i
  · exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  · exact (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  · exact Measure.le_add_left le_rfl

/-! ### Step 3–5: Closed 1-form, fixed hole periods `c_h`, and `c_{hole_i} = d i` -/

lemma dir2_hole_setup {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    ∃ (K : ℕ) (U : Fin K → Set ℂ) (p : Fin K → ℂ) (unbdd : Fin K)
      (r_cut : Fin K → ℝ) (ζ_h : Fin K → ℂ → ℝ),
      (∀ h, IsConnected (U h) ∧ IsClosed (U h) ∧ U h ⊆ Ωᶜ ∧ p h ∈ interior (U h)) ∧
      (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (U h₁) (U h₂)) ∧
      (∀ z ∈ Ωᶜ, ∃ h, z ∈ U h) ∧
      (∀ h, h ≠ unbdd → IsCompact (U h)) ∧
      (¬ Bornology.IsBounded (U unbdd)) ∧
      (∀ h, 0 < r_cut h ∧ ContDiff ℝ smTop (ζ_h h) ∧
        (h ≠ unbdd → ∃ V₁ : Set ℂ, IsOpen V₁ ∧ U h ⊆ V₁ ∧
          (∀ z ∈ V₁, ζ_h h z = 1) ∧
          HasCompactSupport (ζ_h h) ∧ tsupport (ζ_h h) ⊆ Ω ∪ U h ∧
          ∀ i : Fin D.N, Disjoint (tsupport (ζ_h h)) (Metric.closedBall (D.zs i) (r_cut h)))) := by
  obtain ⟨K, U, unbdd, hU, hU_disj, hU_cov, hU_cpct⟩ := finite_complement_components hΩ
  choose p hp using fun h => (hU h).2.2.2
  have hunbdd : ¬ Bornology.IsBounded (U unbdd) := by
    intro hbd
    have hsub_all : Set.univ ⊆ (⋃ h : Fin K, U h) ∪ closure Ω := fun z _ => by
      by_cases hz : z ∈ Ω
      · exact Or.inr (subset_closure hz)
      · obtain ⟨h, hh⟩ := hU_cov z hz; exact Or.inl (Set.mem_iUnion.mpr ⟨h, hh⟩)
    have hcpct_all : IsCompact ((⋃ h : Fin K, U h) ∪ closure Ω) := by
      refine IsCompact.union (isCompact_iUnion fun h => ?_) hΩ.2.2.1
      by_cases hhu : h = unbdd
      · subst hhu; exact Metric.isCompact_of_isClosed_isBounded (hU h).2.1 hbd
      · exact hU_cpct h hhu
    exfalso
    obtain ⟨R, hR⟩ := (hcpct_all.of_isClosed_subset isClosed_univ hsub_all).isBounded.subset_closedBall (0 : ℂ)
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [le_max_right R 0])] at hmem
    linarith only [hmem, le_max_left R 0]
  have hex_cut : ∀ h : Fin K, ∃ (r_h : ℝ) (ζ : ℂ → ℝ), 0 < r_h ∧ ContDiff ℝ smTop ζ ∧
      (h ≠ unbdd → ∃ V₁ : Set ℂ, IsOpen V₁ ∧ U h ⊆ V₁ ∧
        (∀ z ∈ V₁, ζ z = 1) ∧
        HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∪ U h ∧
        ∀ i : Fin D.N, Disjoint (tsupport ζ) (Metric.closedBall (D.zs i) r_h)) := fun h => by
    by_cases hhu : h = unbdd
    · exact ⟨1, fun _ => 1, one_pos, contDiff_const, fun hn => absurd hhu hn⟩
    · have hcp : IsCompact (U h) := hU_cpct h hhu
      let S_other : Set ℂ := (⋃ j ∈ Finset.univ.erase h, U j) ∪ Set.range D.zs
      have hS_cl : IsClosed S_other :=
        (isClosed_biUnion_finset fun j _ => (hU j).2.1).union (Set.finite_range D.zs).isClosed
      have hdisj : Disjoint (U h) S_other := by
        rw [Set.disjoint_left]; intro z hzh hzS
        rcases hzS with hzU | hzr
        · obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzU
          exact Set.disjoint_left.mp (hU_disj h j (Finset.ne_of_mem_erase hj).symm) hzh hzj
        · obtain ⟨i, rfl⟩ := hzr; exact (hU h).2.2.1 hzh (D.hzs_mem i)
      have hS_ne : S_other.Nonempty := ⟨p unbdd, Or.inl (Set.mem_iUnion₂.mpr
        ⟨unbdd, Finset.mem_erase.mpr ⟨Ne.symm hhu, Finset.mem_univ _⟩, interior_subset (hp unbdd)⟩)⟩
      obtain ⟨d, hd_pos, hd⟩ : ∃ d > 0, ∀ z ∈ U h, d ≤ Metric.infDist z S_other := by
        by_cases hne : (U h).Nonempty
        · obtain ⟨z₀, hz₀, hmin⟩ := hcp.exists_isMinOn hne (Metric.continuous_infDist_pt S_other).continuousOn
          have hpos : 0 < Metric.infDist z₀ S_other :=
            (hS_cl.notMem_iff_infDist_pos hS_ne).mp (Set.disjoint_left.mp hdisj hz₀)
          exact ⟨Metric.infDist z₀ S_other, hpos, fun z hz => hmin hz⟩
        · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
      let K_in : Set ℂ := {z : ℂ | Metric.infDist z (U h) ≤ d / 4}
      let V_out : Set ℂ := {z : ℂ | Metric.infDist z (U h) < d / 2}
      have hKin_cpct : IsCompact K_in := by
        obtain ⟨R, hR⟩ := hcp.isBounded.subset_closedBall (0 : ℂ)
        refine (isCompact_closedBall (0 : ℂ) (R + d / 4)).of_isClosed_subset
          (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) fun z hz => ?_
        obtain ⟨w, hw, hdw⟩ := hcp.exists_infDist_eq_dist (hU h).1.nonempty z
        rw [Metric.mem_closedBall]
        have h1 : dist z w ≤ d / 4 := by change Metric.infDist z (U h) ≤ d / 4 at hz; rwa [hdw] at hz
        have h2 : dist w 0 ≤ R := Metric.mem_closedBall.mp (hR hw)
        exact (dist_triangle z w 0).trans (by linarith only [h1, h2])
      have hKV : K_in ⊆ V_out := fun z hz => by
        change Metric.infDist z (U h) ≤ d / 4 at hz
        exact lt_of_le_of_lt hz (show d / 4 < d / 2 by linarith only [hd_pos])
      obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_zero⟩ :=
        exists_smooth_cutoff hKin_cpct (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const) hKV
      have hts_sub : tsupport ζ ⊆ {z : ℂ | Metric.infDist z (U h) ≤ d / 2} :=
        closure_minimal (fun z hz => by
          by_contra hgt
          exact hz (hζ_zero.2 z fun hv => hgt (show Metric.infDist z (U h) ≤ d / 2 from le_of_lt hv)))
          (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
      refine ⟨d / 4, ζ, by linarith only [hd_pos], hζ_cd, fun _ => ?_⟩
      refine ⟨{z : ℂ | Metric.infDist z (U h) < d / 4},
        isOpen_lt (Metric.continuous_infDist_pt _) continuous_const,
        fun z hz => by change Metric.infDist z (U h) < d / 4; rw [Metric.infDist_zero_of_mem hz]; linarith only [hd_pos],
        fun z hz => hζ_one z (show Metric.infDist z (U h) ≤ d / 4 from le_of_lt hz), ?_, ?_, ?_⟩
      · exact ((isCompact_closedBall (0 : ℂ) (Classical.choose (hcp.isBounded.subset_closedBall 0) + d / 2)).of_isClosed_subset
          (isClosed_tsupport ζ) fun z hz => by
            have hdist : Metric.infDist z (U h) ≤ d / 2 := hts_sub hz
            obtain ⟨w, hw, hdw⟩ := hcp.exists_infDist_eq_dist (hU h).1.1 z
            have h2 : dist w 0 ≤ Classical.choose (hcp.isBounded.subset_closedBall 0) :=
              Metric.mem_closedBall.mp (Classical.choose_spec (hcp.isBounded.subset_closedBall 0) hw)
            rw [Metric.mem_closedBall]; exact (dist_triangle z w 0).trans (by linarith only [hdw ▸ hdist, h2]))
      · intro z hz
        by_cases hzΩ : z ∈ Ω
        · exact Or.inl hzΩ
        · obtain ⟨j, hzj⟩ := hU_cov z hzΩ
          by_cases hjh : j = h
          · exact Or.inr (hjh ▸ hzj)
          · exfalso
            obtain ⟨w, hw, hdw⟩ := hcp.exists_infDist_eq_dist (hU h).1.1 z
            have h1 : d ≤ Metric.infDist w S_other := hd w hw
            have h2 : Metric.infDist w S_other ≤ dist w z :=
              Metric.infDist_le_dist_of_mem (Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjh, Finset.mem_univ _⟩, hzj⟩))
            have h3 : dist w z ≤ d / 2 := by rw [dist_comm, ← hdw]; exact hts_sub hz
            linarith only [h1, h2, h3, hd_pos]
      · intro i; rw [Set.disjoint_left]; intro z hz hzi
        obtain ⟨w, hw, hdw⟩ := hcp.exists_infDist_eq_dist (hU h).1.1 z
        have h1 : d ≤ Metric.infDist w S_other := hd w hw
        have h2 : Metric.infDist w S_other ≤ dist w (D.zs i) :=
          Metric.infDist_le_dist_of_mem (Or.inr ⟨i, rfl⟩)
        have h3 : dist w z ≤ d / 2 := by rw [dist_comm, ← hdw]; exact hts_sub hz
        have h4 : dist z (D.zs i) ≤ d / 4 := Metric.mem_closedBall.mp hzi
        have h5 := dist_triangle w z (D.zs i)
        linarith only [h1, h2, h3, h4, h5, hd_pos]
  choose r_cut ζ_h hcut using hex_cut
  exact ⟨K, U, p, unbdd, r_cut, ζ_h, fun h => ⟨(hU h).1, (hU h).2.1, (hU h).2.2.1, hp h⟩,
    hU_disj, hU_cov, hU_cpct, hunbdd, hcut⟩

/-! ### Helper: fixed vortex cutoffs and period identification `c_h` / `c_{hole_i} = d i` -/

lemma dir2_vortex_cutoffs {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    ∃ (r_v : ℝ) (ζ_v : Fin D.N → ℂ → ℝ),
      0 < r_v ∧ r_v < D.r / 2 ∧
      (∀ i : Fin D.N,
        ContDiff ℝ smTop (ζ_v i) ∧
        HasCompactSupport (ζ_v i) ∧
        tsupport (ζ_v i) ⊆ Ω ∧
        (∀ z : ℂ, ‖z - D.zs i‖ ≤ r_v / 2 → ζ_v i z = 1) ∧
        (∀ z : ℂ, 3 * r_v / 4 ≤ ‖z - D.zs i‖ → ζ_v i z = 0) ∧
        (∀ j : Fin D.N, j ≠ i → Disjoint (tsupport (ζ_v i)) (Metric.closedBall (D.zs j) r_v)) ∧
        Metric.closedBall (D.zs i) (3 * r_v / 4) ⊆ Ω) ∧
    (∀ i j : Fin D.N, j ≠ i → 3 * r_v ≤ dist (D.zs i) (D.zs j)) := by
  by_cases hN : D.N = 0
  · refine ⟨min (D.r / 4) 1, fun i => fun _ => 0,
      lt_min (div_pos D.hr_pos (by norm_num)) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith only [D.hr_pos]),
      fun i => absurd i.isLt (by omega),
      fun i => absurd i.isLt (by omega)⟩
  have hsep_fr : ∃ d_fr > 0, ∀ i : Fin D.N, d_fr ≤ Metric.infDist (D.zs i) (frontier Ω) := by
    have hfr_ne := frontier_nonempty_of_smoothDom hΩ
    have hpos : ∀ i : Fin D.N, 0 < Metric.infDist (D.zs i) (frontier Ω) := fun i =>
      (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun h => h.2 (by rw [hΩ.1.interior_eq]; exact D.hzs_mem i)
    let i0 : Fin D.N := ⟨0, Nat.pos_of_ne_zero hN⟩
    obtain ⟨im, _, hmin⟩ := Finset.univ.exists_min_image (fun i : Fin D.N => Metric.infDist (D.zs i) (frontier Ω))
      ⟨i0, Finset.mem_univ _⟩
    exact ⟨Metric.infDist (D.zs im) (frontier Ω), hpos im, fun i => hmin i (Finset.mem_univ _)⟩
  have hsep_pt : ∃ d_pt > 0, ∀ i j : Fin D.N, i ≠ j → d_pt ≤ dist (D.zs i) (D.zs j) := by
    let P := (Finset.univ : Finset (Fin D.N × Fin D.N)).filter (fun q => q.1 ≠ q.2)
    by_cases hPe : P.Nonempty
    · obtain ⟨qm, hqm, hmin⟩ := P.exists_min_image (fun q => dist (D.zs q.1) (D.zs q.2)) hPe
      have hne : qm.1 ≠ qm.2 := (Finset.mem_filter.mp hqm).2
      exact ⟨dist (D.zs qm.1) (D.zs qm.2), dist_pos.mpr fun h => hne (D.hzs_inj h),
        fun i j hij => hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
    · exact ⟨1, one_pos, fun i j hij => False.elim (hPe ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)⟩
  obtain ⟨d_fr, hdfr_pos, hdfr⟩ := hsep_fr
  obtain ⟨d_pt, hdpt_pos, hdpt⟩ := hsep_pt
  let r_v : ℝ := min (D.r / 4) (min (d_fr / 2) (d_pt / 3))
  have hrv_pos : 0 < r_v := lt_min (div_pos D.hr_pos (by norm_num))
    (lt_min (half_pos hdfr_pos) (div_pos hdpt_pos (by norm_num)))
  have hrv_lt : r_v < D.r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [D.hr_pos])
  have hcut : ∀ i : Fin D.N, ∃ ζ : ℂ → ℝ,
      ContDiff ℝ smTop ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ z : ℂ, ‖z - D.zs i‖ ≤ r_v / 2 → ζ z = 1) ∧
      (∀ z : ℂ, 3 * r_v / 4 ≤ ‖z - D.zs i‖ → ζ z = 0) ∧
      (∀ j : Fin D.N, j ≠ i → Disjoint (tsupport ζ) (Metric.closedBall (D.zs j) r_v)) ∧
      Metric.closedBall (D.zs i) (3 * r_v / 4) ⊆ Ω := fun i => by
    obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_zero⟩ := exists_smooth_cutoff
      (isCompact_closedBall (D.zs i) (r_v / 2))
      (Metric.isOpen_ball (x := D.zs i) (ε := 3 * r_v / 4))
      (Metric.closedBall_subset_ball (by linarith only [hrv_pos]))
    have hts : tsupport ζ ⊆ Metric.closedBall (D.zs i) (3 * r_v / 4) :=
      closure_minimal (fun z hz => by
        by_contra hnot; rw [Metric.mem_closedBall] at hnot; push Not at hnot
        exact hz (hζ_zero.2 z (by rw [Metric.mem_ball]; linarith only [hnot]))) Metric.isClosed_closedBall
    have hcb_sub : Metric.closedBall (D.zs i) (3 * r_v / 4) ⊆ Ω := fun z hz => by
      have hdist : dist z (D.zs i) ≤ 3 * r_v / 4 := Metric.mem_closedBall.mp hz
      have hfr := hdfr i
      have hrv_fr : r_v ≤ d_fr / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hlt_fr : dist z (D.zs i) < Metric.infDist (D.zs i) (frontier Ω) := by linarith only [hdist, hfr, hrv_fr, hrv_pos]
      have hball_sub : Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω)) ⊆ Ω := by
        have hconn : IsConnected (Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω))) :=
          (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr (lt_of_le_of_lt dist_nonneg hlt_fr))
        have hno_fr : Disjoint (Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω))) (frontier Ω) := by
          rw [Set.disjoint_left]; intro w hw hwf
          have := Metric.infDist_le_dist_of_mem (x := D.zs i) hwf
          rw [Metric.mem_ball, dist_comm] at hw; linarith only [this, hw]
        by_contra hnot
        obtain ⟨z', hz'_ball, hz'_not⟩ := Set.not_subset.mp hnot
        have h1 : (Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω)) ∩ Ω).Nonempty :=
          ⟨D.zs i, Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hlt_fr), D.hzs_mem i⟩
        have h2 : (Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω)) ∩ (closure Ω)ᶜ).Nonempty :=
          ⟨z', hz'_ball, fun hcl =>
            Set.disjoint_left.mp hno_fr hz'_ball ⟨hcl, fun hi => hz'_not (interior_subset hi)⟩⟩
        have hcov : Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω)) ⊆ Ω ∪ (closure Ω)ᶜ :=
          fun w hw => by
            by_cases hwΩ : w ∈ Ω; exact Or.inl hwΩ
            exact Or.inr fun hcl => Set.disjoint_left.mp hno_fr hw ⟨hcl, fun hi => hwΩ (interior_subset hi)⟩
        have hdisj : Metric.ball (D.zs i) (Metric.infDist (D.zs i) (frontier Ω)) ∩ (Ω ∩ (closure Ω)ᶜ) = ∅ := by
          ext w; simp; intro _ hw; exact subset_closure hw
        have := hconn.2 Ω (closure Ω)ᶜ hΩ.1 isClosed_closure.isOpen_compl hcov h1 h2
        rw [hdisj] at this; exact Set.not_nonempty_empty this
      exact hball_sub (Metric.mem_ball.mpr hlt_fr)
    refine ⟨ζ, hζ_cd,
      (isCompact_closedBall (D.zs i) (3 * r_v / 4)).of_isClosed_subset (isClosed_tsupport ζ) hts,
      hts.trans hcb_sub, fun z hz => hζ_one z (by rwa [Metric.mem_closedBall, dist_eq_norm]),
      fun z hz => hζ_zero.2 z (by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hz]), ?_, hcb_sub⟩
    · intro j hji; rw [Set.disjoint_left]; intro z hz hzj
      have h1 : dist z (D.zs i) ≤ 3 * r_v / 4 := Metric.mem_closedBall.mp (hts hz)
      have h2 : dist z (D.zs j) ≤ r_v := Metric.mem_closedBall.mp hzj
      have h3 : d_pt ≤ dist (D.zs i) (D.zs j) := hdpt i j hji.symm
      have h4 : r_v ≤ d_pt / 3 := (min_le_right _ _).trans (min_le_right _ _)
      have h5 := dist_triangle_left (D.zs i) (D.zs j) z
      linarith only [h1, h2, h3, h4, h5, hrv_pos]
  choose ζ_v hζv using hcut
  refine ⟨r_v, ζ_v, hrv_pos, hrv_lt, hζv, fun i j hji => ?_⟩
  have h4 : r_v ≤ d_pt / 3 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [hdpt i j hji.symm, h4]

private lemma dir2_ae_O_to_Ω {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {f g : ℂ → ℝ} (h : f =ᵐ[volume.restrict (Ω \ Set.range D.zs)] g) :
    f =ᵐ[volume.restrict Ω] g := by
  have hO_open : IsOpen (Ω \ Set.range D.zs) := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  change ∀ᵐ a ∂(volume.restrict Ω), f a = g a
  rw [ae_iff, Measure.restrict_apply' hΩ.1.measurableSet]
  have h1 := ae_iff.mp h; rw [Measure.restrict_apply' hO_open.measurableSet] at h1
  exact le_antisymm ((measure_mono (show {a | ¬f a = g a} ∩ Ω ⊆ ({a | ¬f a = g a} ∩ (Ω \ Set.range D.zs)) ∪ Set.range D.zs from
    fun z ⟨hneq, hzΩ⟩ =>
      by by_cases hO : z ∈ Ω \ Set.range D.zs; exact Or.inl ⟨hneq, hO⟩
         exact Or.inr (by by_contra hnr; exact hO ⟨hzΩ, hnr⟩))).trans
    ((measure_union_le (μ := volume) _ _).trans (by rw [h1, (Set.finite_range D.zs).measure_zero volume, add_zero]))) bot_le

private lemma dir2_muw_integral {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (g ψ : ℂ → ℝ) :
    2 * Real.pi * ∫ z, g z * ψ z ∂μw D = ∫ z in Ω, wFun D z * (g z * ψ z) := by
  have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hw_nn : ∀ z ∈ Ω, 0 ≤ wFun D z := fun z hz =>
    inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
  have hmeas_w : Measurable (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)) :=
    ENNReal.measurable_ofReal.comp ((measurable_wFun D).const_mul _)
  unfold μw
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hzΩ => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (by positivity)) (hw_nn z hzΩ))]
  calc 2 * Real.pi * ((2 * Real.pi)⁻¹ * wFun D z * (g z * ψ z))
      = (2 * Real.pi * (2 * Real.pi)⁻¹) * (wFun D z * (g z * ψ z)) := by ring
    _ = wFun D z * (g z * ψ z) := by rw [mul_inv_cancel₀ h2pi_ne, one_mul]

private lemma dir2_vortex_pair_expand {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Y_sm ζ : ℂ → ℝ} {K_ζ : Set ℂ} {Y : XSub hΩ D}
    (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp0 Y.1)
    (hYx_ae : dx Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp1 Y.1)
    (hYy_ae : dy Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp2 Y.1)
    (hζ : ContDiff ℝ smTop ζ) (hV_test : IsTestFun D ζ)
    (hKζ_cpct : IsCompact K_ζ) (hKζ_Op : K_ζ ⊆ Ω \ Set.range D.zs)
    (hsupp : ∀ z ∉ K_ζ, dx ζ z = 0 ∧ dy ζ z = 0)
    (hw_cd : ContDiffOn ℝ smTop (wFun D) (Ω \ Set.range D.zs))
    (hdxY_cd : ContDiffOn ℝ smTop (dx Y_sm) (Ω \ Set.range D.zs))
    (hdyY_cd : ContDiffOn ℝ smTop (dy Y_sm) (Ω \ Set.range D.zs)) :
    2 * Real.pi * @inner ℝ (HSpace D) _ Y.1 (embedTest hΩ D ζ hV_test) =
      (∫ z in Ω, D.χ z * Y_sm z * ζ z) +
      (∫ z in Ω, wFun D z * (dx Y_sm z * dx ζ z + dy Y_sm z * dy ζ z)) := by
  have hY_Ω := dir2_ae_O_to_Ω hΩ D hY_ae
  have hY1_Ω := dir2_ae_O_to_Ω hΩ D hYx_ae
  have hY2_Ω := dir2_ae_O_to_Ω hΩ D hYy_ae
  have hE0 : comp0 (embedTest hΩ D ζ hV_test) =ᵐ[μχ D] ζ :=
    ((qmp_comp 0 (comp_le_μtot 0)).ae (memLp_packGrad hΩ D hV_test).coeFn_toLp).mono fun _ h => h
  have hE1 : comp1 (embedTest hΩ D ζ hV_test) =ᵐ[μw D] dx ζ :=
    ((qmp_comp 1 (comp_le_μtot 1)).ae (memLp_packGrad hΩ D hV_test).coeFn_toLp).mono fun _ h => h
  have hE2 : comp2 (embedTest hΩ D ζ hV_test) =ᵐ[μw D] dy ζ :=
    ((qmp_comp 2 (comp_le_μtot 2)).ae (memLp_packGrad hΩ D hV_test).coeFn_toLp).mono fun _ h => h
  have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have ht0 : 2 * Real.pi * ∫ z, comp0 Y.1 z * comp0 (embedTest hΩ D ζ hV_test) z ∂μχ D =
      ∫ z in Ω, D.χ z * Y_sm z * ζ z := by
    have h1 : ∫ z, comp0 Y.1 z * comp0 (embedTest hΩ D ζ hV_test) z ∂μχ D =
        ∫ z, comp0 Y.1 z * ζ z ∂μχ D := integral_congr_ae (hE0.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, integral_chi_mul_eq_μχ hΩ D, mul_inv_cancel_left₀ h2pi_ne]
    exact integral_congr_ae (hY_Ω.mono fun z hz => by dsimp only; rw [hz]; ring)
  have ht1 : 2 * Real.pi * ∫ z, comp1 Y.1 z * comp1 (embedTest hΩ D ζ hV_test) z ∂μw D =
      ∫ z in Ω, wFun D z * (dx Y_sm z * dx ζ z) := by
    have h1 : ∫ z, comp1 Y.1 z * comp1 (embedTest hΩ D ζ hV_test) z ∂μw D =
        ∫ z, comp1 Y.1 z * dx ζ z ∂μw D := integral_congr_ae (hE1.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, dir2_muw_integral hΩ D]
    exact integral_congr_ae (hY1_Ω.mono fun z hz => by dsimp only; rw [hz])
  have ht2 : 2 * Real.pi * ∫ z, comp2 Y.1 z * comp2 (embedTest hΩ D ζ hV_test) z ∂μw D =
      ∫ z in Ω, wFun D z * (dy Y_sm z * dy ζ z) := by
    have h1 : ∫ z, comp2 Y.1 z * comp2 (embedTest hΩ D ζ hV_test) z ∂μw D =
        ∫ z, comp2 Y.1 z * dy ζ z ∂μw D := integral_congr_ae (hE2.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, dir2_muw_integral hΩ D]
    exact integral_congr_ae (hY2_Ω.mono fun z hz => by dsimp only; rw [hz])
  have hmk_int : ∀ (f g : ℂ → ℝ), ContinuousOn f (Ω \ Set.range D.zs) →
      Continuous g → (∀ z ∉ K_ζ, g z = 0) →
      IntegrableOn (fun z => f z * g z) Ω volume := fun f g hf hg hgz => by
    have hc : ContinuousOn (fun z => f z * g z) K_ζ := (hf.mono hKζ_Op).mul hg.continuousOn
    have hi : Integrable (K_ζ.indicator fun z => f z * g z) volume :=
      (hc.integrableOn_compact hKζ_cpct).integrable_indicator hKζ_cpct.isClosed.measurableSet
    exact hi.integrableOn.congr_fun (fun z _ => by
      by_cases hz : z ∈ K_ζ
      · exact Set.indicator_of_mem hz _
      · rw [Set.indicator_of_notMem hz, hgz z hz, mul_zero]) hΩ.1.measurableSet
  have hi1 : IntegrableOn (fun z => wFun D z * (dx Y_sm z * dx ζ z)) Ω volume :=
    (hmk_int (fun z => wFun D z * dx Y_sm z) (dx ζ)
      (hw_cd.mul hdxY_cd).continuousOn (contDiff_dx hζ).continuous (fun z hz => (hsupp z hz).1)).congr_fun
      (fun _ _ => by ring) hΩ.1.measurableSet
  have hi2 : IntegrableOn (fun z => wFun D z * (dy Y_sm z * dy ζ z)) Ω volume :=
    (hmk_int (fun z => wFun D z * dy Y_sm z) (dy ζ)
      (hw_cd.mul hdyY_cd).continuousOn (contDiff_dy hζ).continuous (fun z hz => (hsupp z hz).2)).congr_fun
      (fun _ _ => by ring) hΩ.1.measurableSet
  have hsum12 : (∫ z in Ω, wFun D z * (dx Y_sm z * dx ζ z)) +
      (∫ z in Ω, wFun D z * (dy Y_sm z * dy ζ z)) =
      ∫ z in Ω, wFun D z * (dx Y_sm z * dx ζ z + dy Y_sm z * dy ζ z) := by
    rw [← integral_add hi1 hi2]
    exact setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
  rw [inner_HSpace_eq_sum Y.1 (embedTest hΩ D ζ hV_test), mul_add, mul_add, ht0, ht1, ht2, add_assoc, hsum12]

private lemma dir2_vortex_period_eq {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε Y_sm A₀₁ A₀₂ ζ : ℂ → ℝ} {K_ζ : Set ℂ} {d : Fin D.N → ℤ} {uH : XSub hΩ D}
    {i : Fin D.N} {r_v : ℝ}
    (hHε : ContDiff ℝ smTop Hε)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp0 (((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH).1))
    (hYx_ae : dx Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp1 (((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH).1))
    (hYy_ae : dy Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp2 (((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH).1))
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω))
    (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    (hA0_wcurl : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, (-(A₀₂ z) * dx φ z + A₀₁ z * dy φ z -
        (if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0) * φ z) = 0)
    (hw_cd : ContDiffOn ℝ smTop (wFun D) (Ω \ Set.range D.zs))
    (hdxY_cd : ContDiffOn ℝ smTop (dx Y_sm) (Ω \ Set.range D.zs))
    (hdyY_cd : ContDiffOn ℝ smTop (dy Y_sm) (Ω \ Set.range D.zs))
    (hrv_pos : 0 < r_v)
    (hζ_cd : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ω)
    (hζ_one : ∀ z : ℂ, ‖z - D.zs i‖ ≤ r_v / 2 → ζ z = 1)
    (hζ_disj : ∀ j : Fin D.N, j ≠ i → Disjoint (tsupport ζ) (Metric.closedBall (D.zs j) r_v))
    (hKζ_cpct : IsCompact K_ζ) (hKζ_Op : K_ζ ⊆ Ω \ Set.range D.zs)
    (hsupp : ∀ z ∉ K_ζ, dx ζ z = 0 ∧ dy ζ z = 0) :
    ∫ z in Ω, (-((A₀₂ z - wFun D z * dx Y_sm z)) * dx ζ z +
      (A₀₁ z + wFun D z * dy Y_sm z) * dy ζ z) = 2 * Real.pi * (d i : ℝ) := by
  let O_punc : Set ℂ := Ω \ Set.range D.zs
  let ω₁ : ℂ → ℝ := fun z => A₀₁ z + wFun D z * dy Y_sm z
  let ω₂ : ℂ → ℝ := fun z => A₀₂ z - wFun D z * dx Y_sm z
  have hV_test : IsTestFun D ζ :=
    ⟨hζ_cd, hζ_cs, hζ_sub, fun j => by
      by_cases hji : j = i
      · subst hji; exact ⟨r_v / 2, half_pos hrv_pos, fun z hz => by
          have := hζ_one z (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le)
          have h0 := hζ_one (D.zs j) (by rw [sub_self, norm_zero]; exact (half_pos hrv_pos).le)
          rw [this, h0]⟩
      · exact ⟨r_v, hrv_pos, fun z hz => by
          have h1 : ζ z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            Set.disjoint_left.mp (hζ_disj j hji) hm (Metric.ball_subset_closedBall hz)
          have h0 : ζ (D.zs j) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            Set.disjoint_left.mp (hζ_disj j hji) hm (Metric.mem_closedBall_self hrv_pos.le)
          rw [h1, h0]⟩⟩
  let Y : XSub hΩ D := (∑ j, (d j : ℝ) • Gvec hΩ D j) - uH
  have hY_Ω : Y_sm =ᵐ[volume.restrict Ω] comp0 Y.1 := dir2_ae_O_to_Ω hΩ D hY_ae
  have hY_pair : @inner ℝ (HSpace D) _ Y.1 (embedTest hΩ D ζ hV_test) =
      (d i : ℝ) - ∫ z, Hε z * ζ z ∂μχ D := by
    have hVmem : embedTest hΩ D ζ hV_test ∈ XSub hΩ D :=
      Submodule.le_topologicalClosure _ ⟨ζ, hV_test, rfl⟩
    let Vsub : XSub hΩ D := ⟨embedTest hΩ D ζ hV_test, hVmem⟩
    change @inner ℝ (XSub hΩ D) _ ((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH) Vsub = _
    rw [inner_sub_left, huH]
    have h1 : @inner ℝ (XSub hΩ D) _ (∑ j, (d j : ℝ) • Gvec hΩ D j) Vsub =
        ∑ j : Fin D.N, (d j : ℝ) * ζ (D.zs j) := by
      change @inner ℝ (HSpace D) _ ((∑ j, (d j : ℝ) • Gvec hΩ D j).1) (embedTest hΩ D ζ hV_test) = _
      rw [show (∑ j : Fin D.N, (d j : ℝ) • Gvec hΩ D j).1 = ∑ j : Fin D.N, (d j : ℝ) • (Gvec hΩ D j).1 from
        by change (XSub hΩ D).subtype _ = _; rw [map_sum]; rfl, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left]; congr 1
      change @inner ℝ (XSub hΩ D) _ (Gvec hΩ D j) Vsub = ζ (D.zs j)
      rw [inner_Gvec]; exact evalCLM_embedTest hΩ D j hV_test
    have h2 : ∑ j : Fin D.N, (d j : ℝ) * ζ (D.zs j) = (d i : ℝ) := by
      rw [Finset.sum_eq_single i]
      · rw [hζ_one (D.zs i) (by rw [sub_self, norm_zero]; exact (half_pos hrv_pos).le), mul_one]
      · intro j _ hji
        rw [image_eq_zero_of_notMem_tsupport fun hm =>
          Set.disjoint_left.mp (hζ_disj j hji) hm (Metric.mem_closedBall_self hrv_pos.le), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2]; congr 1
    refine integral_congr_ae ((qmp_comp 0 (comp_le_μtot 0)).ae (memLp_packGrad hΩ D hV_test).coeFn_toLp |>.mono fun z hz => ?_)
    change Hε z * (memLp_packGrad hΩ D hV_test).toLp (packGrad ζ) (0, z) = Hε z * ζ z
    rw [hz]; rfl
  have hY_expand := dir2_vortex_pair_expand hΩ D hY_ae hYx_ae hYy_ae hζ_cd hV_test
    hKζ_cpct hKζ_Op hsupp hw_cd hdxY_cd hdyY_cd
  have hwc := hA0_wcurl ζ hζ_cd hζ_cs hζ_sub
  have hiA : IntegrableOn (fun z => -(A₀₂ z) * dx ζ z + A₀₁ z * dy ζ z) Ω volume := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
    have hmk : ∀ (g : ℂ → ℝ), MemLp g 2 (volume.restrict Ω) → ∀ (ψ : ℂ → ℝ), ContDiff ℝ smTop ψ →
        IntegrableOn (fun z => g z * ψ z) Ω volume := fun g hg ψ hψ => by
      obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hψ.continuous.continuousOn
      have hψ2 : MemLp ψ 2 (volume.restrict Ω) :=
        MemLp.of_bound hψ.continuous.aestronglyMeasurable (max M 0)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
      exact hg.integrable_mul hψ2
    exact (hmk _ hA02_l2.neg _ (contDiff_dx hζ_cd)).add (hmk _ hA01_l2 _ (contDiff_dy hζ_cd))
  have hiH : IntegrableOn (fun z => D.χ z * Hε z * ζ z) Ω volume :=
    ((D.hχ_cd.continuous.mul hHε.continuous).mul hζ_cd.continuous).continuousOn.integrableOn_compact hΩ.2.2.1
      |>.mono_set subset_closure
  have hiY : IntegrableOn (fun z => D.χ z * Y_sm z * ζ z) Ω volume := by
    have hY_int : Integrable (fun z => comp0 Y.1 z * ζ z) (μχ D) := by
      have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
      obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hζ_cd.continuous.continuousOn
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      have hζ2 : MemLp ζ 2 (μχ D) :=
        MemLp.of_bound hζ_cd.continuous.aestronglyMeasurable (max M 0)
          (hae_Ω.mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
      exact (memLp_comp0 Y.1).integrable_mul hζ2
    have hi := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul D.hχ_cd.continuous.measurable)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hY_int
    exact (hi.const_mul (2 * Real.pi)).congr (by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hY_Ω] with z hzΩ hzY
      simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (by positivity)) (D.hχ_pos z (subset_closure hzΩ)).le), ← hzY]
      field_simp [Real.pi_ne_zero])
  have hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ O_punc := by
    have hr0 : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
    have hna : ∀ᵐ z : ℂ ∂volume, z ∉ Set.range D.zs := ae_iff.mpr (by
      change volume {z : ℂ | ¬z ∉ Set.range D.zs} = 0
      have heq : {z : ℂ | ¬z ∉ Set.range D.zs} = Set.range D.zs := by ext z; simp
      rwa [heq])
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, ae_restrict_of_ae hna] with z hzΩ hnr
    exact ⟨hzΩ, hnr⟩
  have hsplit_lhs : ∫ z in Ω, (-(ω₂ z) * dx ζ z + ω₁ z * dy ζ z) =
      (∫ z in Ω, (-(A₀₂ z) * dx ζ z + A₀₁ z * dy ζ z)) +
      ∫ z in Ω, wFun D z * (dx Y_sm z * dx ζ z + dy Y_sm z * dy ζ z) := by
    have hiW : IntegrableOn (fun z => wFun D z * (dx Y_sm z * dx ζ z + dy Y_sm z * dy ζ z)) Ω volume :=
      ((hw_cd.mul ((hdxY_cd.mul (contDiff_dx hζ_cd).contDiffOn).add
        (hdyY_cd.mul (contDiff_dy hζ_cd).contDiffOn))).continuousOn.mono hKζ_Op
        |>.integrableOn_compact hKζ_cpct).integrable_indicator hKζ_cpct.isClosed.measurableSet
        |>.integrableOn.congr_fun (fun z _ => by
          by_cases hz : z ∈ K_ζ; simp [hz]; have h0 := hsupp z hz; simp [hz, h0.1, h0.2]) hΩ.1.measurableSet
    rw [← integral_add hiA hiW]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by dsimp [ω₁, ω₂]; ring
  have hH_eq : 2 * Real.pi * ∫ z, Hε z * ζ z ∂μχ D = ∫ z in Ω, D.χ z * Hε z * ζ z := by
    rw [integral_chi_mul_eq_μχ hΩ D, mul_inv_cancel_left₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
  have hB_split : (∫ z in Ω, (if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0) * ζ z) =
      (∫ z in Ω, D.χ z * Y_sm z * ζ z) + ∫ z in Ω, D.χ z * Hε z * ζ z := by
    rw [← integral_add hiY hiH]
    exact integral_congr_ae (hae_O.mono fun z hzO => by
      dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hzO h]; ring)
  have hA_eq : ∫ z in Ω, (-(A₀₂ z) * dx ζ z + A₀₁ z * dy ζ z) =
      ∫ z in Ω, (if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0) * ζ z := by
    have hiB : IntegrableOn (fun z => (if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0) * ζ z) Ω volume :=
      (hiY.add hiH).congr (hae_O.mono fun z hzO => by
        dsimp only [Pi.add_apply]; rw [ite_eq_left_iff.mpr fun h => absurd hzO h]; ring)
    linarith only [hwc, integral_sub hiA hiB]
  have hYp := congrArg (2 * Real.pi * ·) hY_pair
  rw [mul_sub, hH_eq] at hYp
  linarith only [hsplit_lhs, hA_eq, hB_split, hY_expand, hYp]

/-- `∫ (-etaY p dx ζ + etaX p dy ζ) = 2π` for any smooth compactly supported `ζ` equal to `1` near `p`. -/
private lemma eta_pair_gen (p : ℂ) (ζ : ℂ → ℝ) (hζ : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hp1 : ∃ r > 0, ∀ z ∈ Metric.ball p r, ζ z = 1) :
    ∫ z, (-(etaY p z) * dx ζ z + etaX p z * dy ζ z) = 2 * Real.pi := by
  obtain ⟨r, hr, hζ1⟩ := hp1
  obtain ⟨ζ₀, hζ₀_cd, _, hζ₀_one, hζ₀_zero⟩ := exists_smooth_cutoff
    (isCompact_closedBall p (r / 2)) (Metric.isOpen_ball (x := p) (ε := 3 * r / 4))
    (Metric.closedBall_subset_ball (by linarith only [hr]))
  have hζ₀_sm : ContDiff ℝ smTop ζ₀ := hζ₀_cd
  have hζ₀_cs : HasCompactSupport ζ₀ :=
    (isCompact_closedBall p (3 * r / 4)).of_isClosed_subset (isClosed_tsupport ζ₀)
      (closure_minimal (fun z hz => by
        by_contra hnot; rw [Metric.mem_closedBall] at hnot; push Not at hnot
        exact hz (hζ₀_zero.2 z (by rw [Metric.mem_ball]; linarith only [hnot]))) Metric.isClosed_closedBall)
  have hsub_zero : ∫ z, (-(etaY p z) * dx (ζ - ζ₀) z + etaX p z * dy (ζ - ζ₀) z) = 0 := by
    refine closed_form_pair_zero (isOpen_ne (x := p))
      (fun z hz => (eta_contDiffAt hz).1.contDiffWithinAt)
      (fun z hz => (eta_contDiffAt hz).2.contDiffWithinAt)
      (fun z hz => (eta_closed hz).symm)
      (hζ.sub hζ₀_sm) (hζ_cs.sub hζ₀_cs) fun z hz => ?_
    change z ≠ p; rintro rfl
    have hev : (ζ - ζ₀) =ᶠ[nhds z] 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))) fun w hw => by
        simp [hζ1 w (Metric.ball_subset_ball (by linarith only [hr]) hw),
              hζ₀_one w (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw).le)]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  have hbase := eta_cutoff_integral p hr hζ₀_sm
    (fun z hz => hζ₀_one z (by rwa [Metric.mem_closedBall, dist_eq_norm]))
    (fun z hz => hζ₀_zero.2 z (by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hz]))
  have hint_one : ∀ (ψ : ℂ → ℝ), ContDiff ℝ smTop ψ → HasCompactSupport ψ →
      (∀ z ∈ Metric.ball p (r / 2), ψ z = 1) →
      Integrable (fun z => -(etaY p z) * dx ψ z + etaX p z * dy ψ z) volume := fun ψ hψ hψcs hψ1 => by
    let K := tsupport ψ \ Metric.ball p (r / 2)
    have hKc : IsCompact K := hψcs.isCompact.of_isClosed_subset
      ((isClosed_tsupport ψ).sdiff Metric.isOpen_ball) Set.sdiff_subset
    have heq_ind : (fun z => -(etaY p z) * dx ψ z + etaX p z * dy ψ z) =
        K.indicator (fun z => -(etaY p z) * dx ψ z + etaX p z * dy ψ z) := funext fun z => by
      by_cases hz : z ∈ K
      · simp [hz]
      · by_cases hts : z ∈ tsupport ψ
        · have hb : z ∈ Metric.ball p (r / 2) := by by_contra hn; exact hz ⟨hts, hn⟩
          have hev : ψ =ᶠ[nhds z] fun _ => 1 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) hψ1
          simp [hz, dx_eq_fderiv (hψ.differentiable smTop_ne_zero z),
                dy_eq_fderiv (hψ.differentiable smTop_ne_zero z), hev.fderiv_eq]
        · have hev : ψ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
          simp [hz, dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev]
    rw [heq_ind]
    have hcont : ContinuousOn (fun z => -(etaY p z) * dx ψ z + etaX p z * dy ψ z) K := fun z hz => by
      have hne : z ≠ p := fun h => by subst h; exact hz.2 (Metric.mem_ball_self (half_pos hr))
      exact (((eta_contDiffAt hne).2.continuousAt.neg.mul (contDiff_dx hψ).continuous.continuousAt).add
        ((eta_contDiffAt hne).1.continuousAt.mul (contDiff_dy hψ).continuous.continuousAt)).continuousWithinAt
    exact (hcont.integrableOn_compact hKc).integrable_indicator hKc.isClosed.measurableSet
  have hi_ζ := hint_one ζ hζ hζ_cs fun z hz => hζ1 z (Metric.ball_subset_ball (by linarith only [hr]) hz)
  have hi_ζ0 := hint_one ζ₀ hζ₀_sm hζ₀_cs fun z hz => hζ₀_one z (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le)
  have hlin : (∫ z, (-(etaY p z) * dx (ζ - ζ₀) z + etaX p z * dy (ζ - ζ₀) z)) =
      (∫ z, (-(etaY p z) * dx ζ z + etaX p z * dy ζ z)) -
      ∫ z, (-(etaY p z) * dx ζ₀ z + etaX p z * dy ζ₀ z) := by
    rw [← integral_sub hi_ζ hi_ζ0]
    congr 1; funext z
    have hd1x := hζ.differentiable smTop_ne_zero z
    have hd0x := hζ₀_sm.differentiable smTop_ne_zero z
    have hx : dx (ζ - ζ₀) z = dx ζ z - dx ζ₀ z := by
      rw [dx_eq_fderiv (hd1x.sub hd0x), fderiv_sub hd1x hd0x, sub_apply, ← dx_eq_fderiv hd1x, ← dx_eq_fderiv hd0x]
    have hy : dy (ζ - ζ₀) z = dy ζ z - dy ζ₀ z := by
      rw [dy_eq_fderiv (hd1x.sub hd0x), fderiv_sub hd1x hd0x, sub_apply, ← dy_eq_fderiv hd1x, ← dy_eq_fderiv hd0x]
    rw [hx, hy]; ring
  linarith only [hsub_zero, hbase, hlin]

/-- `∫ (-etaY p dx ζ + etaX p dy ζ) = 0` when `p ∉ tsupport ζ`. -/
private lemma eta_pair_zero (p : ℂ) (ζ : ℂ → ℝ) (hζ : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hp_out : p ∉ tsupport ζ) :
    ∫ z, (-(etaY p z) * dx ζ z + etaX p z * dy ζ z) = 0 :=
  closed_form_pair_zero (isOpen_ne (x := p))
    (fun z hz => (eta_contDiffAt hz).1.contDiffWithinAt)
    (fun z hz => (eta_contDiffAt hz).2.contDiffWithinAt)
    (fun z hz => (eta_closed hz).symm)
    hζ hζ_cs fun z hz => by change z ≠ p; rintro rfl; exact hp_out hz

/-- Pairing `ω = dφ + ∑ c_all j · eta(p_all j)` against a hole cutoff `ζ` extracts `2π · c_all j₀`. -/
private lemma dir2_pair_period {M : ℕ} {Ω O O_punc : Set ℂ} {ω₁ ω₂ φ : ℂ → ℝ}
    {U_all : Fin M → Set ℂ} {p_all : Fin M → ℂ} {c_all : Fin M → ℝ} {unbdd_all : Fin M}
    (hOo : IsOpen O) (hOO : O ⊆ O_punc) (hOp_Ω : O_punc ⊆ Ω)
    (hU_disj_Op : ∀ j : Fin M, U_all j ⊆ O_puncᶜ) (hp_all : ∀ j : Fin M, p_all j ∈ U_all j)
    (hφ_cd : ContDiffOn ℝ smTop φ O)
    (hφ_grad : ∀ z ∈ O, dx φ z = ω₁ z - ∑ j : Fin M, c_all j * etaX (p_all j) z ∧
      dy φ z = ω₂ z - ∑ j : Fin M, c_all j * etaY (p_all j) z)
    (j₀ : Fin M) (ζ : ℂ → ℝ) (K_ζ : Set ℂ)
    (hζ : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hKζc : IsCompact K_ζ) (hKζO : K_ζ ⊆ O)
    (hsuppζ : ∀ z ∉ K_ζ, dx ζ z = 0 ∧ dy ζ z = 0)
    (hp1 : ∃ r > 0, ∀ z ∈ Metric.ball (p_all j₀) r, ζ z = 1)
    (hpout : ∀ j : Fin M, j ≠ j₀ → p_all j ∉ tsupport ζ) :
    ∫ z in Ω, (-(ω₂ z) * dx ζ z + ω₁ z * dy ζ z) = 2 * Real.pi * c_all j₀ := by
  have hKζ_ne : K_ζ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hconst : ∀ z : ℂ, fderiv ℝ ζ z = 0 := fun z => by
      have h0 := hsuppζ z (by simp [hne])
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv (hζ.differentiable smTop_ne_zero z),
          ← dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), h0.1, h0.2]; simp
    obtain ⟨r, hr, hζ1⟩ := hp1
    have h0_eq : ζ (p_all j₀) = 0 := by
      obtain ⟨R, hR⟩ := hζ_cs.isCompact.isBounded.subset_closedBall (p_all j₀)
      let w : ℂ := p_all j₀ + ((max R 0 + 1 : ℝ) : ℂ)
      have hnw : w ∉ tsupport ζ := fun ht => by
        have := Metric.mem_closedBall.mp (hR ht)
        rw [dist_eq_norm, show w - p_all j₀ = ((max R 0 + 1 : ℝ) : ℂ) by dsimp [w]; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith only [le_max_right R 0])] at this
        linarith only [this, le_max_left R 0]
      have hw0 : ζ w = 0 := image_eq_zero_of_notMem_tsupport hnw
      have hsame := is_const_of_fderiv_eq_zero (hζ.differentiable smTop_ne_zero) hconst (p_all j₀) w
      exact hsame.trans hw0
    have h1_eq : ζ (p_all j₀) = 1 := hζ1 (p_all j₀) (Metric.mem_ball_self hr)
    linarith only [h0_eq, h1_eq]
  obtain ⟨d_χ, hdχ_pos, hdχ⟩ : ∃ d > 0, ∀ z ∈ K_ζ, Metric.ball z (2 * d) ⊆ O := by
    have hOc_ne : Oᶜ.Nonempty := ⟨p_all unbdd_all, fun h => hU_disj_Op unbdd_all (hp_all unbdd_all) (hOO h)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hKζc.exists_isMinOn hKζ_ne (Metric.continuous_infDist_pt Oᶜ).continuousOn
    have hd_pos : 0 < Metric.infDist z₀ Oᶜ :=
      (hOo.isClosed_compl.notMem_iff_infDist_pos hOc_ne).mp fun h => h (hKζO hz₀)
    refine ⟨Metric.infDist z₀ Oᶜ / 3, by linarith only [hd_pos], fun z hz w hw => ?_⟩
    by_contra hn
    have h1 := Metric.infDist_le_dist_of_mem (x := z) (show w ∈ Oᶜ from hn)
    have h2 : Metric.infDist z₀ Oᶜ ≤ Metric.infDist z Oᶜ := hmin hz
    rw [Metric.mem_ball, dist_comm] at hw; linarith only [h1, h2, hw, hd_pos]
  let K_ζ' : Set ℂ := {z : ℂ | Metric.infDist z K_ζ ≤ d_χ}
  have hKζ'_cpct : IsCompact K_ζ' := by
    obtain ⟨R, hR⟩ := hKζc.isBounded.subset_closedBall (0 : ℂ)
    exact (isCompact_closedBall (0 : ℂ) (R + d_χ)).of_isClosed_subset
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) fun z hz => by
        obtain ⟨w, hw, hdw⟩ := hKζc.exists_infDist_eq_dist hKζ_ne z
        change Metric.infDist z K_ζ ≤ d_χ at hz; rw [hdw] at hz
        rw [Metric.mem_closedBall]
        exact (dist_triangle z w 0).trans (by linarith only [hz, Metric.mem_closedBall.mp (hR hw)])
  let U_mid : Set ℂ := {z : ℂ | Metric.infDist z K_ζ < 3 * d_χ / 2}
  have hKζ'_Umid : K_ζ' ⊆ U_mid := fun z hz => by
    change Metric.infDist z K_ζ ≤ d_χ at hz
    exact lt_of_le_of_lt hz (show d_χ < 3 * d_χ / 2 by linarith only [hdχ_pos])
  obtain ⟨χ_φ, hχφ_cd, _, hχφ_one, hχφ_zero⟩ :=
    exists_smooth_cutoff hKζ'_cpct (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const) hKζ'_Umid
  have hχφ_sm : ContDiff ℝ smTop χ_φ := hχφ_cd
  have hφ_ext_cd : ContDiff ℝ smTop (fun z => χ_φ z * φ z) := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hzO : z ∈ O
    · exact hχφ_sm.contDiffAt.mul (hφ_cd.contDiffAt (hOo.mem_nhds hzO))
    · have hgt : 3 * d_χ / 2 < Metric.infDist z K_ζ := by
        by_contra hle; push Not at hle
        obtain ⟨w, hw, hdw⟩ := hKζc.exists_infDist_eq_dist hKζ_ne z
        exact hzO (hdχ w hw (Metric.mem_ball.mpr (by rw [← hdw]; linarith only [hle, hdχ_pos])))
      have hev : (fun w => χ_φ w * φ w) =ᶠ[nhds z] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (Metric.continuous_infDist_pt K_ζ)).mem_nhds hgt)
          fun w hw => by
            have hgt' : 3 * d_χ / 2 < Metric.infDist w K_ζ := hw
            simp [hχφ_zero.2 w (by change ¬Metric.infDist w K_ζ < 3 * d_χ / 2; linarith only [hgt'])]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_pair_zero : ∫ z, (-(dy (fun w => χ_φ w * φ w) z) * dx ζ z +
      dx (fun w => χ_φ w * φ w) z * dy ζ z) = 0 :=
    closed_form_pair_zero isOpen_univ (contDiff_dx hφ_ext_cd).contDiffOn (contDiff_dy hφ_ext_cd).contDiffOn
      (fun z _ => dx_dy_comm hφ_ext_cd z) hζ hζ_cs (Set.subset_univ _)
  have hsupp_Ω : ∫ z in Ω, (-(ω₂ z) * dx ζ z + ω₁ z * dy ζ z) =
      ∫ z, (-(ω₂ z) * dx ζ z + ω₁ z * dy ζ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzΩ => by
      have hnK : z ∉ K_ζ := fun h => hzΩ (hOp_Ω (hOO (hKζO h)))
      have h0 := hsuppζ z hnK; simp [h0.1, h0.2]
  rw [hsupp_Ω]
  have hpt : ∀ z : ℂ, (-(ω₂ z) * dx ζ z + ω₁ z * dy ζ z) =
      (-(dy (fun w => χ_φ w * φ w) z) * dx ζ z + dx (fun w => χ_φ w * φ w) z * dy ζ z) +
      ∑ j : Fin M, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) := fun z => by
    by_cases hzK : z ∈ K_ζ
    · have hzO : z ∈ O := hKζO hzK
      have hgr := hφ_grad z hzO
      have hev_χ : χ_φ =ᶠ[nhds z] fun _ => 1 :=
        Filter.eventually_of_mem ((isOpen_lt (Metric.continuous_infDist_pt K_ζ) continuous_const).mem_nhds
          (show Metric.infDist z K_ζ < d_χ by rw [Metric.infDist_zero_of_mem hzK]; exact hdχ_pos))
          fun w hw => hχφ_one w (show Metric.infDist w K_ζ ≤ d_χ from le_of_lt hw)
      have hev_eq : (fun w => χ_φ w * φ w) =ᶠ[nhds z] φ :=
        hev_χ.mono fun w hw => by change χ_φ w * φ w = φ w; rw [hw, one_mul]
      have hx_eq : dx (fun w => χ_φ w * φ w) z = dx φ z := by
        rw [dx_eq_fderiv (hφ_ext_cd.differentiable smTop_ne_zero z), hev_eq.fderiv_eq,
            ← dx_eq_fderiv ((hφ_cd.contDiffAt (hOo.mem_nhds hzO)).differentiableAt smTop_ne_zero)]
      have hy_eq : dy (fun w => χ_φ w * φ w) z = dy φ z := by
        rw [dy_eq_fderiv (hφ_ext_cd.differentiable smTop_ne_zero z), hev_eq.fderiv_eq,
            ← dy_eq_fderiv ((hφ_cd.contDiffAt (hOo.mem_nhds hzO)).differentiableAt smTop_ne_zero)]
      rw [hx_eq, hy_eq, hgr.1, hgr.2]
      have hsum_eq : ∑ j : Fin M, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) =
          -(∑ j : Fin M, c_all j * etaY (p_all j) z) * dx ζ z +
          (∑ j : Fin M, c_all j * etaX (p_all j) z) * dy ζ z := by
        have h1 : ∀ j : Fin M, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) =
            -(c_all j * etaY (p_all j) z) * dx ζ z + (c_all j * etaX (p_all j) z) * dy ζ z := fun _ => by ring
        calc ∑ j : Fin M, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z)
            = ∑ j : Fin M, (-(c_all j * etaY (p_all j) z) * dx ζ z + (c_all j * etaX (p_all j) z) * dy ζ z) :=
              Finset.sum_congr rfl fun j _ => h1 j
          _ = (∑ j : Fin M, -(c_all j * etaY (p_all j) z) * dx ζ z) +
              (∑ j : Fin M, (c_all j * etaX (p_all j) z) * dy ζ z) := Finset.sum_add_distrib
          _ = -(∑ j : Fin M, c_all j * etaY (p_all j) z) * dx ζ z +
              (∑ j : Fin M, c_all j * etaX (p_all j) z) * dy ζ z := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hsum_eq]; ring
    · have h0 := hsuppζ z hzK; simp [h0.1, h0.2]
  have hi_φ : Integrable (fun z => -(dy (fun w => χ_φ w * φ w) z) * dx ζ z +
      dx (fun w => χ_φ w * φ w) z * dy ζ z) volume := by
    have hcont : Continuous (fun z => -(dy (fun w => χ_φ w * φ w) z) * dx ζ z +
        dx (fun w => χ_φ w * φ w) z * dy ζ z) :=
      ((contDiff_dy hφ_ext_cd).continuous.neg.mul (contDiff_dx hζ).continuous).add
        ((contDiff_dx hφ_ext_cd).continuous.mul (contDiff_dy hζ).continuous)
    refine (hcont.continuousOn.integrableOn_compact hKζc).integrable_indicator hKζc.isClosed.measurableSet |>.congr
      (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ K_ζ; simp [hz]; have h0 := hsuppζ z hz; simp [hz, h0.1, h0.2])
  have hi_j : ∀ j : Fin M, Integrable (fun z => c_all j * (-(etaY (p_all j) z) * dx ζ z +
      etaX (p_all j) z * dy ζ z)) volume := fun j => by
    have hcont : ContinuousOn (fun z => c_all j * (-(etaY (p_all j) z) * dx ζ z +
        etaX (p_all j) z * dy ζ z)) K_ζ := fun z hz => by
      have hne : z ≠ p_all j := fun h => by
        have hzO := hKζO hz; exact hU_disj_Op j (h ▸ hp_all j) (hOO hzO)
      exact continuousAt_const.mul (((eta_contDiffAt hne).2.continuousAt.neg.mul
        (contDiff_dx hζ).continuous.continuousAt).add
        ((eta_contDiffAt hne).1.continuousAt.mul (contDiff_dy hζ).continuous.continuousAt)) |>.continuousWithinAt
    refine (hcont.integrableOn_compact hKζc).integrable_indicator hKζc.isClosed.measurableSet |>.congr
      (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ K_ζ; simp [hz]; have h0 := hsuppζ z hz; simp [hz, h0.1, h0.2])
  have hsum_gen : ∀ S : Finset (Fin M),
      Integrable (fun z => ∑ j ∈ S, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z)) volume ∧
      (∫ z, ∑ j ∈ S, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z)) =
        ∑ j ∈ S, ∫ z, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) := fun S => by
    induction S using Finset.induction with
    | empty =>
      refine ⟨?_, ?_⟩
      · change Integrable (fun _ : ℂ => (∑ j ∈ (∅ : Finset (Fin M)), c_all j * (-(etaY (p_all j) _) * dx ζ _ + etaX (p_all j) _ * dy ζ _))) volume
        exact (integrable_zero ℂ ℝ volume).congr (Filter.Eventually.of_forall fun _ => by simp only [Pi.zero_apply, Finset.sum_empty])
      · simp only [Finset.sum_empty, integral_zero]
    | @insert a s ha ih =>
      have hi_ins : Integrable (fun z => ∑ j ∈ insert a s, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z)) volume :=
        ((hi_j a).add ih.1).congr (Filter.Eventually.of_forall fun z => by
          dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha])
      refine ⟨hi_ins, ?_⟩
      rw [integral_congr_ae (Filter.Eventually.of_forall fun z => Finset.sum_insert ha),
          integral_add (hi_j a) ih.1, ih.2, Finset.sum_insert ha]
  have ⟨hi_sum, hint_sum⟩ := hsum_gen Finset.univ
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add hi_φ hi_sum, hφ_pair_zero, zero_add, hint_sum]
  have hterm : ∀ j : Fin M, ∫ z, c_all j * (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) =
      c_all j * ∫ z, (-(etaY (p_all j) z) * dx ζ z + etaX (p_all j) z * dy ζ z) := fun j =>
    integral_const_mul _ _
  rw [Finset.sum_congr rfl fun j _ => hterm j,
      Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) fun j _ hne => by
        rw [eta_pair_zero (p_all j) ζ hζ hζ_cs (hpout j hne), mul_zero],
      eta_pair_gen (p_all j₀) ζ hζ hζ_cs hp1, mul_comm]

/-- For any compact `K ⊆ O_punc`, the closed 1-form `ω = (A₀₁ + w dy Y_sm, A₀₂ - w dx Y_sm)`
    satisfies `dx φ = ω₁ - ∑ c_h etaX(p_h) - ∑ d_i etaX(zs i)` on an open neighborhood `O` of `K`,
    with `c_h` given **independently of `K`** by `(2π)⁻¹ ∫_Ω (-ω₂ dx ζ_h + ω₁ dy ζ_h)`! -/
lemma dir2_exact_potential {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε Y_sm A₀₁ A₀₂ : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε)
    (d : Fin D.N → ℤ) (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (hY_sm_cd : ContDiffOn ℝ smTop Y_sm (Ω \ Set.range D.zs))
    (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp0 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1))
    (hYx_ae : dx Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp1 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1))
    (hYy_ae : dy Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)]
      comp2 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1))
    (hY_pde : ∀ z ∈ Ω \ Set.range D.zs,
      dx (fun u => wFun D u * dx Y_sm u) z + dy (fun u => wFun D u * dy Y_sm u) z =
        D.χ z * (Y_sm z + Hε z))
    (hA01_cd : ContDiffOn ℝ smTop A₀₁ (Ω \ Set.range D.zs))
    (hA02_cd : ContDiffOn ℝ smTop A₀₂ (Ω \ Set.range D.zs))
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω))
    (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    (hA0_curl : ∀ z ∈ Ω \ Set.range D.zs,
      dx A₀₂ z - dy A₀₁ z = if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0)
    (hA0_wcurl : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, ((-A₀₂ z) * dx φ z + A₀₁ z * dy φ z -
        (if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0) * φ z) = 0) :
    let O_punc : Set ℂ := Ω \ Set.range D.zs
    let ω₁ : ℂ → ℝ := fun z => A₀₁ z + wFun D z * dy Y_sm z
    let ω₂ : ℂ → ℝ := fun z => A₀₂ z - wFun D z * dx Y_sm z
    ∃ (K : ℕ) (p : Fin K → ℂ) (c : Fin K → ℝ) (r_p : Fin K → ℝ),
      (∀ h, p h ∉ closure Ω ∧ 0 < r_p h ∧ Disjoint (Metric.closedBall (p h) (2 * r_p h)) (closure Ω)) ∧
      (∀ K_sub : Set ℂ, IsCompact K_sub → K_sub ⊆ O_punc →
        ∃ (O : Set ℂ) (φ : ℂ → ℝ),
          IsOpen O ∧ K_sub ⊆ O ∧ O ⊆ O_punc ∧ ContDiffOn ℝ smTop φ O ∧
          (∀ z ∈ O,
            dx φ z = ω₁ z - (∑ h : Fin K, c h * etaX (p h) z) - ∑ i : Fin D.N, (d i : ℝ) * etaX (D.zs i) z ∧
            dy φ z = ω₂ z - (∑ h : Fin K, c h * etaY (p h) z) - ∑ i : Fin D.N, (d i : ℝ) * etaY (D.zs i) z)) := by
  intro O_punc ω₁ ω₂
  have hO_open : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  have hP_ne : ∀ z ∈ O_punc, D.P z ≠ 0 := fun z ⟨hzΩ, hznz⟩ => by
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      have hne : z - D.zs i ≠ 0 := sub_ne_zero.mpr fun h => hznz ⟨i, h.symm⟩
      exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr hne))
        (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
  have hw_cd : ContDiffOn ℝ smTop (wFun D) O_punc := fun z hz => by
    have hk_ne : D.k z ≠ 0 := (D.hk_pos z (subset_closure hz.1)).ne'
    have hf2_ne : ‖D.P z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hP_ne z hz))
    have hns : ContDiff ℝ smTop (fun w => ‖D.P w‖ ^ 2) := by
      have heq : (fun w => ‖D.P w‖ ^ 2) = fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2 :=
        funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [heq]; exact ((contDiff_re D.hP_cd).pow 2).add ((contDiff_im D.hP_cd).pow 2)
    exact (((D.hk_cd.mul hns).contDiffAt.inv (mul_ne_zero hk_ne hf2_ne))).contDiffWithinAt
  have hdxY_cd : ContDiffOn ℝ smTop (dx Y_sm) O_punc := fun z hz => by
    have h := (hY_sm_cd.contDiffAt (hO_open.mem_nhds hz)).fderiv_right
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
    have h1 := h.clm_apply (contDiffAt_const (c := (1 : ℂ)))
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hz) fun w hw =>
      dx_eq_fderiv ((hY_sm_cd.contDiffAt (hO_open.mem_nhds hw)).differentiableAt smTop_ne_zero))).contDiffWithinAt
  have hdyY_cd : ContDiffOn ℝ smTop (dy Y_sm) O_punc := fun z hz => by
    have h := (hY_sm_cd.contDiffAt (hO_open.mem_nhds hz)).fderiv_right
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
    have h1 := h.clm_apply (contDiffAt_const (c := Complex.I))
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hz) fun w hw =>
      dy_eq_fderiv ((hY_sm_cd.contDiffAt (hO_open.mem_nhds hw)).differentiableAt smTop_ne_zero))).contDiffWithinAt
  have hω1_cd : ContDiffOn ℝ smTop ω₁ O_punc := hA01_cd.add (hw_cd.mul hdyY_cd)
  have hω2_cd : ContDiffOn ℝ smTop ω₂ O_punc := hA02_cd.sub (hw_cd.mul hdxY_cd)
  have hclosed : ∀ z ∈ O_punc, dy ω₁ z = dx ω₂ z := fun z hz => by
    have hA1d := (hA01_cd.contDiffAt (hO_open.mem_nhds hz)).differentiableAt smTop_ne_zero
    have hA2d := (hA02_cd.contDiffAt (hO_open.mem_nhds hz)).differentiableAt smTop_ne_zero
    have hwxd := ((hw_cd.mul hdxY_cd).contDiffAt (hO_open.mem_nhds hz)).differentiableAt smTop_ne_zero
    have hwyd := ((hw_cd.mul hdyY_cd).contDiffAt (hO_open.mem_nhds hz)).differentiableAt smTop_ne_zero
    have hdy_add : dy ω₁ z = dy A₀₁ z + dy (fun u => wFun D u * dy Y_sm u) z := by
      have h := dy_eq_fderiv (hA1d.add hwyd)
      have h' : fderiv ℝ (A₀₁ + fun u => wFun D u * dy Y_sm u) z = fderiv ℝ A₀₁ z + fderiv ℝ (fun u => wFun D u * dy Y_sm u) z :=
        fderiv_add hA1d hwyd
      change dy (A₀₁ + fun u => wFun D u * dy Y_sm u) z = _
      rw [h, h', add_apply, ← dy_eq_fderiv hA1d, ← dy_eq_fderiv hwyd]
    have hdx_sub : dx ω₂ z = dx A₀₂ z - dx (fun u => wFun D u * dx Y_sm u) z := by
      have h := dx_eq_fderiv (hA2d.sub hwxd)
      have h' : fderiv ℝ (A₀₂ - fun u => wFun D u * dx Y_sm u) z = fderiv ℝ A₀₂ z - fderiv ℝ (fun u => wFun D u * dx Y_sm u) z :=
        fderiv_sub hA2d hwxd
      change dx (A₀₂ - fun u => wFun D u * dx Y_sm u) z = _
      rw [h, h', sub_apply, ← dx_eq_fderiv hA2d, ← dx_eq_fderiv hwxd]
    have hc : dx A₀₂ z - dy A₀₁ z = D.χ z * (Y_sm z + Hε z) := by
      have h := hA0_curl z hz
      change dx A₀₂ z - dy A₀₁ z = (if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0) at h
      rwa [ite_eq_left_iff.mpr fun hn => absurd hz hn] at h
    have hp := hY_pde z hz
    linarith only [hdy_add, hdx_sub, hc, hp]
  -- Assemble the holes of `O_punc`: `U_h` (`Fin K`) plus singletons `{D.zs i}` (`Fin D.N`)!
  obtain ⟨K, U_h, p_h, unbdd, r_cut, ζ_h, hUh, hUh_disj, hUh_cov, hUh_cpct, hUh_unbdd, hcut_h⟩ :=
    dir2_hole_setup hΩ D
  obtain ⟨r_v, ζ_v, hrv_pos, _, hcut_v, hsep_v⟩ := dir2_vortex_cutoffs hΩ D
  let M : ℕ := K + D.N
  let U_all : Fin M → Set ℂ := Fin.addCases U_h (fun i => {D.zs i})
  let p_all : Fin M → ℂ := Fin.addCases p_h D.zs
  let unbdd_all : Fin M := Fin.castAdd D.N unbdd
  have hp_not_cl : ∀ h : Fin K, p_h h ∉ closure Ω := fun h hcl => by
    have hio : p_h h ∈ interior (U_h h) := (hUh h).2.2.2
    obtain ⟨w, hw_int, hwΩ⟩ := mem_closure_iff.mp hcl (interior (U_h h)) isOpen_interior hio
    exact (hUh h).2.2.1 (interior_subset hw_int) hwΩ
  have hex_rp : ∀ h : Fin K, ∃ r > 0, Disjoint (Metric.closedBall (p_h h) (2 * r)) (closure Ω) := fun h => by
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (p_h h) (hUh h).2.2.2
    refine ⟨ε / 3, by linarith only [hε], Set.disjoint_left.mpr fun z hz hcl => ?_⟩
    have h1 : z ∈ interior (U_h h) := hε_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith only [hε])))
    obtain ⟨w, hw_int, hwΩ⟩ := mem_closure_iff.mp hcl (interior (U_h h)) isOpen_interior h1
    exact (hUh h).2.2.1 (interior_subset hw_int) hwΩ
  choose r_p hr_p using hex_rp
  -- Define the fixed hole periods `c h := (2π)⁻¹ ∫_Ω (-ω₂ dx ζ_h + ω₁ dy ζ_h)` (0 for `unbdd`)!
  let c_h : Fin K → ℝ := fun h =>
    if h = unbdd then 0 else (2 * Real.pi)⁻¹ * ∫ z in Ω, (-(ω₂ z) * dx (ζ_h h) z + ω₁ z * dy (ζ_h h) z)
  -- Fixed compact support `K_fix` containing `tsupport (∇ζ_h)` (for `h ≠ unbdd`) and `tsupport (∇ζ_v i)`
  have hKh_ex : ∀ h : Fin K, ∃ Kh : Set ℂ, IsCompact Kh ∧ Kh ⊆ O_punc ∧
      (h ≠ unbdd → ∀ z ∉ Kh, dx (ζ_h h) z = 0 ∧ dy (ζ_h h) z = 0) := fun h => by
    by_cases hhu : h = unbdd
    · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun hn => absurd hhu hn⟩
    · obtain ⟨V₁, hV1o, hUV1, hζ1, hcs, hts, hdisj⟩ := (hcut_h h).2.2 hhu
      refine ⟨tsupport (ζ_h h) \ V₁, hcs.isCompact.of_isClosed_subset
        ((isClosed_tsupport _).sdiff hV1o) Set.sdiff_subset, ?_, fun _ z hz => ?_⟩
      · intro z ⟨hzt, hznV⟩
        rcases hts hzt with hzΩ | hzU
        · exact ⟨hzΩ, fun ⟨i, hi⟩ => Set.disjoint_left.mp (hdisj i) hzt (hi ▸ Metric.mem_closedBall_self (hcut_h h).1.le)⟩
        · exact absurd (hUV1 hzU) hznV
      · by_cases hzt : z ∈ tsupport (ζ_h h)
        · have hzV : z ∈ V₁ := by by_contra hn; exact hz ⟨hzt, hn⟩
          have hev : ζ_h h =ᶠ[nhds z] fun _ => 1 := Filter.eventually_of_mem (hV1o.mem_nhds hzV) hζ1
          exact ⟨dx_zero_of_ev_zero (show ζ_h h - 1 =ᶠ[nhds z] 0 from hev.mono fun _ hw => by simp [hw]) |> fun _ =>
              by rw [dx_eq_fderiv ((hcut_h h).2.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
            by rw [dy_eq_fderiv ((hcut_h h).2.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
        · have hev : ζ_h h =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzt
          exact ⟨dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev⟩
  choose K_h hKh using hKh_ex
  let K_v : Fin D.N → Set ℂ := fun i => {z : ℂ | r_v / 2 ≤ ‖z - D.zs i‖ ∧ ‖z - D.zs i‖ ≤ 3 * r_v / 4}
  let K_fix : Set ℂ := (⋃ h : Fin K, K_h h) ∪ (⋃ i : Fin D.N, K_v i)
  have hKfix_cpct : IsCompact K_fix :=
    (isCompact_iUnion fun h => (hKh h).1).union (isCompact_iUnion fun i =>
      (isCompact_closedBall (D.zs i) r_v).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hz.2, hrv_pos])
  have hKv_no_zs : ∀ (i j : Fin D.N), j ≠ i → ∀ z ∈ K_v i, z ≠ D.zs j := fun i j hji z hzi heq => by
    subst heq
    have h1 : dist (D.zs i) (D.zs j) ≤ 3 * r_v / 4 := by
      rw [dist_comm, dist_eq_norm]; exact hzi.2
    linarith only [h1, hsep_v i j hji, hrv_pos]
  have hKfix_sub : K_fix ⊆ O_punc := by
    intro z hz; rcases hz with hzH | hzV
    · obtain ⟨h, hzh⟩ := Set.mem_iUnion.mp hzH; exact (hKh h).2.1 hzh
    · obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzV
      refine ⟨(hcut_v i).2.2.2.2.2.2 (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzi.2), fun ⟨j, hj⟩ => ?_⟩
      by_cases hji : j = i
      · subst hji
        change r_v / 2 ≤ ‖z - D.zs j‖ ∧ ‖z - D.zs j‖ ≤ 3 * r_v / 4 at hzi
        rw [hj, sub_self, norm_zero] at hzi; linarith only [hzi.1, hrv_pos]
      · exact hKv_no_zs i j hji z hzi hj.symm
  refine ⟨K, p_h, c_h, r_p, fun h => ⟨hp_not_cl h, (hr_p h).1, (hr_p h).2⟩, fun K_sub hKsub hKsub_O => ?_⟩
  have hU_all : ∀ j : Fin M, IsConnected (U_all j) ∧ IsClosed (U_all j) ∧ U_all j ⊆ O_puncᶜ := fun j => by
    induction j using Fin.addCases with
    | left h =>
      simp only [U_all, Fin.addCases_left]
      refine ⟨(hUh h).1, (hUh h).2.1, fun z hz ⟨hzΩ, _⟩ => (hUh h).2.2.1 hz hzΩ⟩
    | right i =>
      simp only [U_all, Fin.addCases_right]
      refine ⟨isConnected_singleton, isClosed_singleton, fun z hz ⟨_, hnr⟩ => hnr ⟨i, hz.symm⟩⟩
  have hU_all_disj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (U_all j₁) (U_all j₂) := fun j₁ j₂ hne => by
    induction j₁ using Fin.addCases with
    | left h₁ =>
      induction j₂ using Fin.addCases with
      | left h₂ =>
        simp only [U_all, Fin.addCases_left]
        exact hUh_disj h₁ h₂ fun h => hne (by subst h; rfl)
      | right i₂ =>
        simp only [U_all, Fin.addCases_left, Fin.addCases_right]
        rw [Set.disjoint_left]; intro z hz1 hz2
        have hz2' : z = D.zs i₂ := hz2
        exact (hUh h₁).2.2.1 (hz2' ▸ hz1) (D.hzs_mem i₂)
    | right i₁ =>
      induction j₂ using Fin.addCases with
      | left h₂ =>
        simp only [U_all, Fin.addCases_left, Fin.addCases_right]
        rw [Set.disjoint_left]; intro z hz1 hz2
        have hz1' : z = D.zs i₁ := hz1
        exact (hUh h₂).2.2.1 (hz1' ▸ hz2) (D.hzs_mem i₁)
      | right i₂ =>
        simp only [U_all, Fin.addCases_right]
        rw [Set.disjoint_left]; intro z hz1 hz2
        have h1 : z = D.zs i₁ := hz1; have h2 : z = D.zs i₂ := hz2
        exact hne (by congr 1; exact D.hzs_inj (h1.symm.trans h2))
  have hU_all_cov : ∀ z ∈ O_puncᶜ, ∃ j : Fin M, z ∈ U_all j := fun z hz => by
    by_cases hzΩ : z ∈ Ω
    · have hnr : z ∈ Set.range D.zs := by by_contra h; exact hz ⟨hzΩ, h⟩
      obtain ⟨i, rfl⟩ := hnr; exact ⟨Fin.natAdd K i, by simp [U_all]⟩
    · obtain ⟨h, hh⟩ := hUh_cov z hzΩ; exact ⟨Fin.castAdd D.N h, by simp [U_all, hh]⟩
  have hU_all_cpct : ∀ j : Fin M, j ≠ unbdd_all → IsCompact (U_all j) := fun j hj => by
    induction j using Fin.addCases with
    | left h =>
      simp only [U_all, Fin.addCases_left]
      exact hUh_cpct h fun heq => hj (by dsimp [unbdd_all]; subst heq; rfl)
    | right i =>
      simp only [U_all, Fin.addCases_right]; exact isCompact_singleton
  have hp_all : ∀ j : Fin M, p_all j ∈ U_all j := fun j => by
    induction j using Fin.addCases with
    | left h => simp only [U_all, p_all, Fin.addCases_left]; exact interior_subset (hUh h).2.2.2
    | right i => simp [U_all, p_all]
  obtain ⟨O, φ, c_all, hOo, hKO, hOO, hc_unbdd, hφ_cd, hφ_grad⟩ :=
    exists_exact_potential_with_holes hO_open (hKsub.union hKfix_cpct)
      (Set.union_subset hKsub_O hKfix_sub) U_all p_all unbdd_all
      hU_all hU_all_disj hU_all_cov hU_all_cpct
      (by simp only [U_all, unbdd_all, Fin.addCases_left]; exact hUh_unbdd)
      hp_all hω1_cd hω2_cd hclosed
  refine ⟨O, φ, hOo, Set.subset_union_left.trans hKO, hOO, hφ_cd, fun z hz => ?_⟩
  have hgr := hφ_grad z hz
  -- Rewrite `∑ j : Fin M` into `∑ h : Fin K` + `∑ i : Fin D.N`, then identify `c_all`!
  have hsum_x : (∑ j : Fin M, c_all j * etaX (p_all j) z) =
      (∑ h : Fin K, c_all (Fin.castAdd D.N h) * etaX (p_h h) z) +
      ∑ i : Fin D.N, c_all (Fin.natAdd K i) * etaX (D.zs i) z := by
    rw [Fin.sum_univ_add]; simp [p_all]
  have hsum_y : (∑ j : Fin M, c_all j * etaY (p_all j) z) =
      (∑ h : Fin K, c_all (Fin.castAdd D.N h) * etaY (p_h h) z) +
      ∑ i : Fin D.N, c_all (Fin.natAdd K i) * etaY (D.zs i) z := by
    rw [Fin.sum_univ_add]; simp [p_all]
  have hpair_period := dir2_pair_period (unbdd_all := unbdd_all) hOo hOO (fun z hz => hz.1)
    (fun j => (hU_all j).2.2) hp_all hφ_cd hφ_grad
  have hc_h_eq : ∀ h : Fin K, c_all (Fin.castAdd D.N h) = c_h h := fun h => by
    by_cases hhu : h = unbdd
    · subst hhu; simp only [c_h, ite_true]; exact hc_unbdd
    · obtain ⟨V₁, hV1o, hUV1, hζ1, hcs, hts, hdisj⟩ := (hcut_h h).2.2 hhu
      have hK_sub_O : K_h h ⊆ O := fun z hz => hKO (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨h, hz⟩)))
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hV1o (p_h h) (hUV1 (interior_subset (hUh h).2.2.2))
      have hp_eq := hpair_period (Fin.castAdd D.N h) (ζ_h h) (K_h h) (hcut_h h).2.1 hcs (hKh h).1 hK_sub_O
        ((hKh h).2.2 hhu) ⟨r₁, hr₁, fun z hz => hζ1 z (hball₁ (by simpa [p_all] using hz))⟩ fun j hne => by
          intro hmem
          induction j using Fin.addCases with
          | left h' =>
            simp only [p_all, Fin.addCases_left] at hmem
            have hh' : h' ≠ h := fun heq => hne (by subst heq; rfl)
            rcases hts hmem with hzΩ | hzU
            · exact (hUh h').2.2.1 (interior_subset (hUh h').2.2.2) hzΩ
            · exact Set.disjoint_left.mp (hUh_disj h' h hh') (interior_subset (hUh h').2.2.2) hzU
          | right i =>
            simp only [p_all, Fin.addCases_right] at hmem
            exact Set.disjoint_left.mp (hdisj i) hmem (Metric.mem_closedBall_self (hcut_h h).1.le)
      dsimp [c_h]; simp only [hhu, ite_false]
      rw [hp_eq, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  have hc_v_eq : ∀ i : Fin D.N, c_all (Fin.natAdd K i) = (d i : ℝ) := fun i => by
    have hζv_i := hcut_v i
    have hKv_sub_O : K_v i ⊆ O := fun z hz => hKO (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩)))
    have hKv_sub_Op : K_v i ⊆ O_punc := fun z hz =>
      ⟨hζv_i.2.2.2.2.2.2 (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2), fun ⟨j, hj⟩ => by
        by_cases hji : j = i
        · subst hji
          change r_v / 2 ≤ ‖z - D.zs j‖ ∧ ‖z - D.zs j‖ ≤ 3 * r_v / 4 at hz
          rw [hj, sub_self, norm_zero] at hz; linarith only [hz.1, hrv_pos]
        · exact hKv_no_zs i j hji z hz hj.symm⟩
    have hKv_cpct : IsCompact (K_v i) :=
      (isCompact_closedBall (D.zs i) r_v).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hz.2, hrv_pos]
    have hsupp_vi : ∀ z ∉ K_v i, dx (ζ_v i) z = 0 ∧ dy (ζ_v i) z = 0 := fun z hz => by
      by_cases h1 : ‖z - D.zs i‖ < r_v / 2
      · have hev : ζ_v i =ᶠ[nhds z] fun _ => 1 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h1)
            fun w hw => hζv_i.2.2.2.1 w (le_of_lt hw)
        exact ⟨by rw [dx_eq_fderiv (hζv_i.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
               by rw [dy_eq_fderiv (hζv_i.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
      · have h2 : 3 * r_v / 4 < ‖z - D.zs i‖ := by by_contra hle; exact hz ⟨le_of_not_gt h1, le_of_not_gt hle⟩
        have hev : ζ_v i =ᶠ[nhds z] 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h2)
            fun w hw => hζv_i.2.2.2.2.1 w (le_of_lt hw)
        exact ⟨dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev⟩
    have hp_eq := hpair_period (Fin.natAdd K i) (ζ_v i) (K_v i) hζv_i.1 hζv_i.2.1 hKv_cpct hKv_sub_O
      hsupp_vi ⟨r_v / 2, half_pos hrv_pos, fun z hz => hζv_i.2.2.2.1 z (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.mp (by simpa [p_all] using hz)).le)⟩ fun j hne => by
        intro hmem
        induction j using Fin.addCases with
        | left h =>
          simp only [p_all, Fin.addCases_left] at hmem
          exact (hUh h).2.2.1 (interior_subset (hUh h).2.2.2) (hζv_i.2.2.1 hmem)
        | right j' =>
          simp only [p_all, Fin.addCases_right] at hmem
          have hj' : j' ≠ i := fun heq => hne (by subst heq; rfl)
          exact Set.disjoint_left.mp (hζv_i.2.2.2.2.2.1 j' hj') hmem (Metric.mem_closedBall_self hrv_pos.le)
    -- Now compute the LHS using `dir2_vortex_period_eq`!
    have htot : ∫ z in Ω, (-(ω₂ z) * dx (ζ_v i) z + ω₁ z * dy (ζ_v i) z) = 2 * Real.pi * (d i : ℝ) :=
      dir2_vortex_period_eq hΩ D hHε huH hY_ae hYx_ae hYy_ae hA01_l2 hA02_l2 hA0_wcurl
        hw_cd hdxY_cd hdyY_cd hrv_pos hζv_i.1 hζv_i.2.1 hζv_i.2.2.1 hζv_i.2.2.2.1
        hζv_i.2.2.2.2.2.1 hKv_cpct hKv_sub_Op hsupp_vi
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) (hp_eq.symm.trans htot)
  constructor
  · rw [hgr.1, hsum_x]; simp_rw [hc_h_eq, hc_v_eq]; ring
  · rw [hgr.2, hsum_y]; simp_rw [hc_h_eq, hc_v_eq]; ring

end IntProj
end GeoFreeBdy
