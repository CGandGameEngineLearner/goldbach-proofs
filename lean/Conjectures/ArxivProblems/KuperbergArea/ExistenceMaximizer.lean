import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.AreaPolygon

open MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal BoundedContinuousFunction

namespace KuperbergArea

/-! ### 1. Basic Geometry Helpers and Continuity of Convex Hull Area -/

private lemma abs_coord_le_one_of_dot2_eq_one {u : Pt} (hu : dot2 u u = 1) :
    |u.1| ≤ 1 ∧ |u.2| ≤ 1 := by
  have h1 : u.1 ^ 2 ≤ 1 := by unfold dot2 at hu; nlinarith [sq_nonneg u.2]
  have h2 : u.2 ^ 2 ≤ 1 := by unfold dot2 at hu; nlinarith [sq_nonneg u.1]
  exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith),
    abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)⟩

private lemma abs_dot2_sub_le_two_mul_dist {u x y : Pt} (hu : dot2 u u = 1) :
    |dot2 u x - dot2 u y| ≤ 2 * dist x y := by
  rcases abs_coord_le_one_of_dot2_eq_one hu with ⟨hu1, hu2⟩
  have hd1 : |x.1 - y.1| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using norm_fst_le (x - y)
  have hd2 : |x.2 - y.2| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using norm_snd_le (x - y)
  have hdiff : dot2 u x - dot2 u y = u.1 * (x.1 - y.1) + u.2 * (x.2 - y.2) := by
    unfold dot2; ring
  rw [hdiff]
  calc
    |u.1 * (x.1 - y.1) + u.2 * (x.2 - y.2)|
        ≤ |u.1 * (x.1 - y.1)| + |u.2 * (x.2 - y.2)| := abs_add_le _ _
    _ = |u.1| * |x.1 - y.1| + |u.2| * |x.2 - y.2| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * dist x y + 1 * dist x y := by
      exact add_le_add
        (mul_le_mul hu1 hd1 (abs_nonneg _) zero_le_one)
        (mul_le_mul hu2 hd2 (abs_nonneg _) zero_le_one)
    _ = 2 * dist x y := by ring

private lemma closedBall_subset_stdSimplex2 :
    Metric.closedBall ((1 / 4 : ℝ), (1 / 4 : ℝ)) (1 / 8) ⊆ stdSimplex2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
  have h1 : |p.1 - 1 / 4| ≤ 1 / 8 := by
    have := le_trans (le_max_left _ _) hp
    simpa [Real.norm_eq_abs] using this
  have h2 : |p.2 - 1 / 4| ≤ 1 / 8 := by
    have := le_trans (le_max_right _ _) hp
    simpa [Real.norm_eq_abs] using this
  rw [abs_le] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

lemma body_stdSimplex2 : Body stdSimplex2 where
  convex := convex_stdSimplex2
  compact := by
    rw [← convexHull_stdSimplex2]
    exact (Set.toFinite ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt)).isCompact_convexHull (𝕜 := ℝ)
  nonempty_int := by
    refine ⟨((1 / 4 : ℝ), (1 / 4 : ℝ)), ?_⟩
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds _ (by norm_num))
      closedBall_subset_stdSimplex2

private lemma isCompact_smul_set {c : ℝ} {S : Set Pt} (hS : IsCompact S) :
    IsCompact (c • S) := by
  have hEq : c • S = (fun x : Pt => c • x) '' S := by
    ext x
    simp [Set.mem_smul_set]
  rw [hEq]
  exact hS.image (continuous_const_smul c)

private lemma interior_triangle_nonempty_of_det2_ne_zero {a b c : Pt}
    (h : det2 (b - a) (c - a) ≠ 0) :
    (interior (convexHull ℝ ({a, b, c} : Set Pt))).Nonempty := by
  let u : Pt := b - a
  let v : Pt := c - a
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, v.1; u.2, v.2]
  have hM : M.det ≠ 0 := by
    have hdet : M.det = det2 u v := by simp [M, Matrix.det_fin_two, det2]; ring
    rwa [hdet]
  have himg : affMap M a '' ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) = {a, b, c} := by
    ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext <;> simp [affMap, matMulPt, M]
      · right; left; ext <;> simp [affMap, matMulPt, M, u]
      · right; right; ext <;> simp [affMap, matMulPt, M, v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 0), Or.inl rfl, by ext <;> simp [affMap, matMulPt, M]⟩
      · exact ⟨(1, 0), Or.inr (Or.inl rfl), by ext <;> simp [affMap, matMulPt, M, u]⟩
      · exact ⟨(0, 1), Or.inr (Or.inr rfl), by ext <;> simp [affMap, matMulPt, M, v]⟩
  have hhull : convexHull ℝ ({a, b, c} : Set Pt) = affMap M a '' stdSimplex2 := by
    rw [← himg, ← affMap_image_convexHull, convexHull_stdSimplex2]
  rw [hhull]
  exact (body_stdSimplex2.image_affMap hM a).nonempty_int

private lemma suppFun_convexHull_range_le {j : ℕ} (v : Fin j → Pt) (u : Pt) {c : ℝ}
    (hc : ∀ i : Fin j, dot2 u (v i) ≤ c) (hj : 0 < j) :
    suppFun (convexHull ℝ (Set.range v)) u ≤ c := by
  have hne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v ⟨0, hj⟩, subset_convexHull ℝ _ ⟨⟨0, hj⟩, rfl⟩⟩
  refine suppFun_le hne fun x hx => ?_
  rw [mem_convexHull_range_iff] at hx
  rcases hx with ⟨w, hw_nn, hw_sum, rfl⟩
  have hdot : dot2 u (∑ i, w i • v i) = ∑ i, w i * dot2 u (v i) := by
    unfold dot2
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdot]
  calc
    ∑ i, w i * dot2 u (v i) ≤ ∑ i, w i * c :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw_nn i)
    _ = (∑ i, w i) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hw_sum, one_mul]

private lemma abs_suppFun_convexHull_range_sub_le {j : ℕ} (hj : 0 < j)
    (v w : Fin j → Pt) {u : Pt} (hu : dot2 u u = 1) :
    |suppFun (convexHull ℝ (Set.range v)) u - suppFun (convexHull ℝ (Set.range w)) u| ≤
      2 * dist v w := by
  have hcomp_v : IsCompact (convexHull ℝ (Set.range v)) :=
    (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hcomp_w : IsCompact (convexHull ℝ (Set.range w)) :=
    (Set.finite_range w).isCompact_convexHull (𝕜 := ℝ)
  have hstep : ∀ a b : Fin j → Pt,
      IsCompact (convexHull ℝ (Set.range b)) →
      suppFun (convexHull ℝ (Set.range a)) u - suppFun (convexHull ℝ (Set.range b)) u ≤
        2 * dist a b := by
    intro a b hcb
    have hle : suppFun (convexHull ℝ (Set.range a)) u ≤
        suppFun (convexHull ℝ (Set.range b)) u + 2 * dist a b := by
      refine suppFun_convexHull_range_le a u (fun i => ?_) hj
      have hbi : dot2 u (b i) ≤ suppFun (convexHull ℝ (Set.range b)) u :=
        le_suppFun hcb (subset_convexHull ℝ _ ⟨i, rfl⟩) u
      have hdiff : dot2 u (a i) - dot2 u (b i) ≤ 2 * dist (a i) (b i) :=
        le_trans (le_abs_self _) (abs_dot2_sub_le_two_mul_dist hu)
      have hdi : dist (a i) (b i) ≤ dist a b := dist_le_pi_dist a b i
      linarith
    linarith
  rw [abs_le]
  refine ⟨?_, hstep v w hcomp_w⟩
  have hrev := hstep w v hcomp_v
  rw [dist_comm] at hrev
  linarith

private lemma area_rect_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) = 4 * a * b := by
  unfold area
  change ((volume.prod volume) (Set.Icc (-a) a ×ˢ Set.Icc (-b) b)).toReal = 4 * a * b
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma area_zero_of_empty_interior_convexHull {j : ℕ} (hj : 0 < j) (v : Fin j → Pt)
    (hempty : ¬ (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ u : Pt, dot2 u u = 1 ∧ ∀ i : Fin j, det2 u (v i - v ⟨0, hj⟩) = 0 := by
  let i0 : Fin j := ⟨0, hj⟩
  by_cases hall : ∀ i : Fin j, v i - v i0 = 0
  · refine ⟨(1, 0), by simp [dot2], fun i => ?_⟩
    rw [hall i]
    simp [det2]
  · push Not at hall
    rcases hall with ⟨i1, hi1⟩
    obtain ⟨r, hr, a, ha⟩ := exists_pos_smul_unitVec hi1
    refine ⟨unitVec a, unitVec_dot_self a, fun i => ?_⟩
    by_contra hne
    have hdet : det2 (v i1 - v i0) (v i - v i0) ≠ 0 := by
      rw [ha, det2_smul_left]
      exact mul_ne_zero (ne_of_gt hr) hne
    have hsub : convexHull ℝ ({v i0, v i1, v i} : Set Pt) ⊆ convexHull ℝ (Set.range v) := by
      refine convexHull_mono ?_
      intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i, rfl⟩
    exact hempty ((interior_triangle_nonempty_of_det2_ne_zero hdet).mono (interior_mono hsub))

/-- The area of the convex hull of `j` points in `ℝ²` is continuous in the tuple of points. -/
theorem area_convexHull_fin_continuous (j : ℕ) :
    Continuous (fun v : Fin j → Pt => area (convexHull ℝ (Set.range v))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hconst : (fun v : Fin 0 → Pt => area (convexHull ℝ (Set.range v))) = fun _ => 0 := by
      ext v
      have hr : Set.range v = ∅ := Set.range_eq_empty v
      simp [hr]
    rw [hconst]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro v
  let P : Set Pt := convexHull ℝ (Set.range v)
  have hP_comp : IsCompact P := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  by_cases hint : (interior P).Nonempty
  · rcases hint with ⟨o, ho⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
    rcases ho with ⟨r, hr, hball_open⟩
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hball_o : Metric.closedBall o ρ ⊆ P :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball_open
    let P₀ : Set Pt := (fun x : Pt => (-o) + x) '' P
    have hP₀_conv : Convex ℝ P₀ := by
      have hEq : P₀ = affMap 1 (-o) '' P :=
        Set.image_congr fun x _ => by simp [affMap, matMulPt_one]
      rw [hEq]
      exact convex_image_affMap 1 (-o) (convex_convexHull ℝ _)
    have hP₀_comp : IsCompact P₀ := hP_comp.image (continuous_const.add continuous_id)
    have hP₀_ball : Metric.closedBall (0 : Pt) ρ ⊆ P₀ := by
      intro x hx
      refine ⟨o + x, ?_, by simp⟩
      apply hball_o
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hP₀_area : area P₀ = area P := area_translate (-o) P
    rw [Metric.continuousAt_iff]
    intro ε hε
    let A : ℝ := area P
    have hA_nn : 0 ≤ A := area_nonneg P
    have hpos_denom : 0 < 3 * (A + 1) := by linarith
    let t : ℝ := min (1 / 2) (ε / (3 * (A + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hpos_denom)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eps : t ≤ ε / (3 * (A + 1)) := min_le_right _ _
    refine ⟨ρ * t / 2, by positivity, fun w hw => ?_⟩
    let Q : Set Pt := convexHull ℝ (Set.range w)
    let Q₀ : Set Pt := (fun x : Pt => (-o) + x) '' Q
    have hQ_comp : IsCompact Q := (Set.finite_range w).isCompact_convexHull (𝕜 := ℝ)
    have hQ_ne : Q.Nonempty := ⟨w ⟨0, hj⟩, subset_convexHull ℝ _ ⟨⟨0, hj⟩, rfl⟩⟩
    have hQ₀_conv : Convex ℝ Q₀ := by
      have hEq : Q₀ = affMap 1 (-o) '' Q :=
        Set.image_congr fun x _ => by simp [affMap, matMulPt_one]
      rw [hEq]
      exact convex_image_affMap 1 (-o) (convex_convexHull ℝ _)
    have hQ₀_comp : IsCompact Q₀ := hQ_comp.image (continuous_const.add continuous_id)
    have hQ₀_ne : Q₀.Nonempty := hQ_ne.image _
    have hQ₀_area : area Q₀ = area Q := area_translate (-o) Q
    let δ : ℝ := 2 * dist v w
    have hδ_lt_tρ : δ < t * ρ := by
      have hdw : dist v w < ρ * t / 2 := by rwa [dist_comm]
      linarith
    have hδ_lt_ρ : δ < ρ := by nlinarith
    have hdiff : ∀ u : Pt, dot2 u u = 1 → |suppFun P₀ u - suppFun Q₀ u| ≤ δ := by
      intro u hu
      have hP_ne : P.Nonempty := ⟨v ⟨0, hj⟩, subset_convexHull ℝ _ ⟨⟨0, hj⟩, rfl⟩⟩
      rw [suppFun_translate hP_comp hP_ne (-o) u, suppFun_translate hQ_comp hQ_ne (-o) u]
      have hsub_eq : dot2 u (-o) + suppFun P u - (dot2 u (-o) + suppFun Q u) =
          suppFun P u - suppFun Q u := by ring
      rw [hsub_eq]
      exact abs_suppFun_convexHull_range_sub_le hj v w hu
    have hinc := smul_subset_of_closedBall_suppFun_dist_le
      hP₀_conv hP₀_comp hQ₀_conv hQ₀_comp hQ₀_ne hρ hδ_lt_ρ hP₀_ball hdiff
    have hlo : (1 - δ / ρ) ^ 2 * A ≤ area Q := by
      calc
        (1 - δ / ρ) ^ 2 * A = area ((1 - δ / ρ) • P₀) := by rw [area_smul_set, hP₀_area]
        _ ≤ area Q₀ := area_mono_of_isCompact hinc.1 hQ₀_comp
        _ = area Q := hQ₀_area
    have hhi : area Q ≤ (1 + δ / ρ) ^ 2 * A := by
      have hcomp2 : IsCompact ((1 + δ / ρ) • P₀) := isCompact_smul_set hP₀_comp
      calc
        area Q = area Q₀ := hQ₀_area.symm
        _ ≤ area ((1 + δ / ρ) • P₀) := area_mono_of_isCompact hinc.2 hcomp2
        _ = (1 + δ / ρ) ^ 2 * A := by rw [area_smul_set, hP₀_area]
    have hδ_nn : 0 ≤ δ := mul_nonneg (by norm_num) dist_nonneg
    have hs_lt : δ / ρ < t := (div_lt_iff₀ hρ).mpr hδ_lt_tρ
    have hs_nn : 0 ≤ δ / ρ := div_nonneg hδ_nn (le_of_lt hρ)
    have hbound1 : (1 + δ / ρ) ^ 2 - 1 ≤ 3 * (δ / ρ) := by nlinarith
    have hbound2 : 1 - (1 - δ / ρ) ^ 2 ≤ 3 * (δ / ρ) := by nlinarith
    have h3tA : 3 * (δ / ρ) * A < ε := by
      have hlt1 : 3 * (δ / ρ) * A < 3 * t * (A + 1) := by nlinarith
      have hle2 : 3 * t * (A + 1) ≤ ε := by
        have := mul_le_mul_of_nonneg_left ht_le_eps (le_of_lt hpos_denom)
        have hEq : 3 * (A + 1) * (ε / (3 * (A + 1))) = ε :=
          mul_div_cancel₀ ε (ne_of_gt hpos_denom)
        linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith
  · obtain ⟨u, hu, hcol⟩ := area_zero_of_empty_interior_convexHull hj v hint
    let i0 : Fin j := ⟨0, hj⟩
    let uperp : Pt := rot90 u
    have huperp : dot2 uperp uperp = 1 := by
      unfold uperp dot2 rot90
      unfold dot2 at hu
      linarith
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, u.2; uperp.1, uperp.2]
    have hMdet : M.det = 1 := by
      simp only [M, uperp, rot90, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      unfold dot2 at hu
      linarith
    let R : ℝ := 1 + ∑ i : Fin j, |dot2 u (v i - v i0)|
    have hR_pos : 0 < R := by
      have : 0 ≤ ∑ i : Fin j, |dot2 u (v i - v i0)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hR_bound : ∀ i : Fin j, |dot2 u (v i - v i0)| ≤ R := by
      intro i
      have h1 : |dot2 u (v i - v i0)| ≤ ∑ k : Fin j, |dot2 u (v k - v i0)| :=
        Finset.single_le_sum (f := fun k => |dot2 u (v k - v i0)|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hstrip : ∀ (w : Fin j → Pt) (δ : ℝ), 0 ≤ δ → dist w v ≤ δ →
        area (convexHull ℝ (Set.range w)) ≤ 4 * (R + 2 * δ) * (2 * δ) := by
      intro w δ hδ hw
      let f : Pt → Pt := affMap M (-matMulPt M (v i0))
      have hf_eq : ∀ p : Pt, f p = (dot2 u (p - v i0), dot2 uperp (p - v i0)) := by
        intro p
        ext <;> simp [f, affMap, matMulPt, M, dot2] <;> ring
      let B : Set Pt := Set.Icc (-(R + 2 * δ)) (R + 2 * δ) ×ˢ Set.Icc (-(2 * δ)) (2 * δ)
      have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
      have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
      have hsub_pts : f '' Set.range w ⊆ B := by
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hf_eq]
        have hdi : dist (w i) (v i) ≤ δ := le_trans (dist_le_pi_dist w v i) hw
        have h1 : |dot2 u (w i - v i0)| ≤ R + 2 * δ := by
          have heq : dot2 u (w i - v i0) = (dot2 u (w i) - dot2 u (v i)) + dot2 u (v i - v i0) := by
            unfold dot2; simp; ring
          rw [heq]
          calc
            |(dot2 u (w i) - dot2 u (v i)) + dot2 u (v i - v i0)|
                ≤ |dot2 u (w i) - dot2 u (v i)| + |dot2 u (v i - v i0)| := abs_add_le _ _
            _ ≤ 2 * dist (w i) (v i) + R := by
              exact add_le_add (abs_dot2_sub_le_two_mul_dist hu) (hR_bound i)
            _ ≤ R + 2 * δ := by linarith
        have h2 : |dot2 uperp (w i - v i0)| ≤ 2 * δ := by
          have h0 : dot2 uperp (v i - v i0) = 0 := by
            simpa [uperp, dot2_rot90_left] using hcol i
          have heq : dot2 uperp (w i - v i0) = dot2 uperp (w i) - dot2 uperp (v i) := by
            have : dot2 uperp (w i - v i0) =
                (dot2 uperp (w i) - dot2 uperp (v i)) + dot2 uperp (v i - v i0) := by
              unfold dot2; simp; ring
            linarith
          rw [heq]
          exact le_trans (abs_dot2_sub_le_two_mul_dist huperp) (by linarith)
        exact ⟨abs_le.mp h1, abs_le.mp h2⟩
      have hsub_hull : f '' convexHull ℝ (Set.range w) ⊆ B := by
        rw [affMap_image_convexHull]
        exact convexHull_min hsub_pts hB_conv
      have harea_f : area (f '' convexHull ℝ (Set.range w)) = area (convexHull ℝ (Set.range w)) := by
        rw [area_affMap, hMdet, abs_one, one_mul]
      rw [← harea_f]
      calc
        area (f '' convexHull ℝ (Set.range w)) ≤ area B := area_mono_of_isCompact hsub_hull hB_comp
        _ = 4 * (R + 2 * δ) * (2 * δ) := area_rect_le (R + 2 * δ) (2 * δ) (by linarith) (by linarith)
    have hP_zero : area P = 0 := by
      have hle := hstrip v 0 le_rfl (by simp)
      linarith [area_nonneg P]
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := min 1 (ε / (8 * (R + 2) + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (8 * (R + 2) + 1) := min_le_right _ _
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    have hle := hstrip w δ (le_of_lt hδ_pos) (le_of_lt hw)
    have hlt_eps : 4 * (R + 2 * δ) * (2 * δ) < ε := by
      have h1 : 4 * (R + 2 * δ) * (2 * δ) ≤ 8 * (R + 2) * δ := by nlinarith
      have h2 : (8 * (R + 2) + 1) * δ ≤ ε := by
        have := mul_le_mul_of_nonneg_left hδ_le_eps (show (0 : ℝ) ≤ 8 * (R + 2) + 1 by linarith)
        rwa [mul_div_cancel₀ _ (show (8 * (R + 2) + 1 : ℝ) ≠ 0 by linarith)] at this
      linarith
    rw [Real.dist_eq, hP_zero, sub_zero, abs_of_nonneg (area_nonneg _)]
    linarith

/-! ### 2. Attainment of `mVal j K` -/

lemma mVal_le_area {K : Set Pt} (hK : Body K) (j : ℕ) : mVal j K ≤ area K := by
  unfold mVal
  by_cases hne : { a : ℝ | ∃ q : Fin j → Pt, (∀ i, q i ∈ K) ∧
      a = area (convexHull ℝ (Set.range q)) }.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨q, hq, rfl⟩
    have hsub : convexHull ℝ (Set.range q) ⊆ K := by
      refine convexHull_min ?_ hK.convex
      rintro _ ⟨i, rfl⟩
      exact hq i
    exact area_mono_of_body hsub hK
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact area_nonneg K

lemma le_mVal_of_inscribed {K : Set Pt} (hK : Body K) {j : ℕ} (v : Fin j → Pt)
    (hv : ∀ i, v i ∈ K) : area (convexHull ℝ (Set.range v)) ≤ mVal j K := by
  unfold mVal
  have hbdd : BddAbove { a : ℝ | ∃ q : Fin j → Pt, (∀ i, q i ∈ K) ∧
      a = area (convexHull ℝ (Set.range q)) } := by
    refine ⟨area K, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hsub : convexHull ℝ (Set.range q) ⊆ K := by
      refine convexHull_min ?_ hK.convex
      rintro _ ⟨i, rfl⟩
      exact hq i
    exact area_mono_of_body hsub hK
  exact le_csSup hbdd ⟨v, hv, rfl⟩

theorem mVal_pos_of_body {K : Set Pt} (hK : Body K) {j : ℕ} (hj : 3 ≤ j) :
    0 < mVal j K := by
  rcases hK.nonempty_int with ⟨o, ho⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
  rcases ho with ⟨r, hr, hball⟩
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  have hmem : ∀ d : Pt, |d.1| ≤ s → |d.2| ≤ s → o + d ∈ K := by
    intro d hd1 hd2
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le hd1 hd2) (half_lt_self hr)
  let v : Fin j → Pt := fun i =>
    if i.val = 0 then o
    else if i.val = 1 then o + (s, 0)
    else if i.val = 2 then o + (0, s)
    else o
  have hoK : o ∈ K := by
    have h0 := hmem (0, 0) (by simp [le_of_lt hs]) (by simp [le_of_lt hs])
    have heq : o + ((0 : ℝ), (0 : ℝ)) = o := by ext <;> simp
    rwa [heq] at h0
  have hv : ∀ i, v i ∈ K := by
    intro i
    simp only [v]
    split_ifs
    · exact hoK
    · exact hmem (s, 0) (by simp [abs_of_pos hs]) (by simp [le_of_lt hs])
    · exact hmem (0, s) (by simp [le_of_lt hs]) (by simp [abs_of_pos hs])
    · exact hoK
  have htri_sub : convexHull ℝ ({o, o + (s, 0), o + (0, s)} : Set Pt) ⊆
      convexHull ℝ (Set.range v) := by
    refine convexHull_mono ?_
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, by simp [v]⟩
    · exact ⟨⟨1, by omega⟩, by simp [v]⟩
    · exact ⟨⟨2, by omega⟩, by simp [v]⟩
  have htri_area : area (convexHull ℝ ({o, o + (s, 0), o + (0, s)} : Set Pt)) = s ^ 2 / 2 := by
    have h := area_triangle o (o + (s, 0)) (o + (0, s))
    have hdet : det2 (o + (s, 0) - o) (o + (0, s) - o) = s ^ 2 := by
      simp [det2]; ring
    rw [hdet, abs_of_nonneg (sq_nonneg s)] at h
    linarith
  have hle1 : s ^ 2 / 2 ≤ area (convexHull ℝ (Set.range v)) := by
    rw [← htri_area]
    exact area_mono_of_isCompact htri_sub ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ))
  have hle2 := le_mVal_of_inscribed hK v hv
  have hs2 : 0 < s ^ 2 / 2 := by positivity
  linarith

theorem exists_max_inscribed_polygon {K : Set Pt} (hK : Body K) (j : ℕ) (_hj : 3 ≤ j) :
    ∃ v : Fin j → Pt, (∀ i, v i ∈ K) ∧ area (convexHull ℝ (Set.range v)) = mVal j K := by
  let S : Set (Fin j → Pt) := Set.univ.pi (fun _ : Fin j => K)
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ => hK.compact
  rcases hK.nonempty_int.mono interior_subset with ⟨x0, hx0⟩
  have hS_ne : S.Nonempty := ⟨fun _ => x0, fun _ _ => hx0⟩
  obtain ⟨v, hvS, hvMax⟩ :=
    hS_comp.exists_isMaxOn hS_ne (area_convexHull_fin_continuous j).continuousOn
  have hvK : ∀ i, v i ∈ K := fun i => hvS i (mem_univ i)
  refine ⟨v, hvK, le_antisymm (le_mVal_of_inscribed hK v hvK) ?_⟩
  unfold mVal
  refine csSup_le ⟨area (convexHull ℝ (Set.range v)), ⟨v, hvK, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hvMax (fun i _ => hq i)

theorem exists_max_inscribed_triangle {K : Set Pt} (hK : Body K) :
    ∃ v : Fin 3 → Pt, (∀ i, v i ∈ K) ∧ area (convexHull ℝ (Set.range v)) = mVal 3 K :=
  exists_max_inscribed_polygon hK 3 (by norm_num)

theorem exists_max_inscribed_pentagon {K : Set Pt} (hK : Body K) :
    ∃ v : Fin 5 → Pt, (∀ i, v i ∈ K) ∧ area (convexHull ℝ (Set.range v)) = mVal 5 K :=
  exists_max_inscribed_polygon hK 5 (by norm_num)

/-! ### 3. Properties, Vertex Bound, Attainment, and Non-Degeneracy of `qVal K` -/

private lemma box_subset_convexHull_corners {R : ℝ} (hR : 0 ≤ R) :
    Set.Icc (-R) R ×ˢ Set.Icc (-R) R ⊆
      convexHull ℝ (Set.range ![(-R, -R), (R, -R), (R, R), (-R, R)]) := by
  intro p hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rw [mem_convexHull_range_iff]
  by_cases hR0 : R = 0
  · subst hR0
    have hp0 : p = (0, 0) := by ext <;> linarith
    refine ⟨![1, 0, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_four]
    · rw [hp0]; ext <;> simp [Fin.sum_univ_four]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    let a : ℝ := (p.1 + R) / (2 * R)
    let b : ℝ := (p.2 + R) / (2 * R)
    have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨![(1 - a) * (1 - b), a * (1 - b), a * b, (1 - a) * b], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg ha0 (by linarith)
      · exact mul_nonneg ha0 hb0
      · exact mul_nonneg (by linarith) hb0
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · ext
      · simp only [Fin.sum_univ_four, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a, b]
        field_simp [ne_of_gt hRpos]
        ring
      · simp only [Fin.sum_univ_four, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a, b]
        field_simp [ne_of_gt hRpos]
        ring

lemma quadBox_encloses_of_isBounded {K : Set Pt} (hK : Bornology.IsBounded K) :
    ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : Pt)
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  refine ⟨![(-R', -R'), (R', -R'), (R', R'), (-R', R')], ?_⟩
  intro p hp
  apply box_subset_convexHull_corners hR'_nn
  have hB : p ∈ Metric.closedBall (0 : Pt) R := hR hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hB
  have h1 : |p.1| ≤ R' :=
    le_trans (by simpa [Real.norm_eq_abs] using le_trans (le_max_left _ _) hB) (le_max_left R 0)
  have h2 : |p.2| ≤ R' :=
    le_trans (by simpa [Real.norm_eq_abs] using le_trans (le_max_right _ _) hB) (le_max_left R 0)
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma qVal_set_bddBelow (K : Set Pt) :
    BddBelow { a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
      a = area (convexHull ℝ (Set.range q)) } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact area_nonneg _

lemma qVal_le_of_enclosure {K : Set Pt} {q : Fin 4 → Pt}
    (hsub : K ⊆ convexHull ℝ (Set.range q)) :
    qVal K ≤ area (convexHull ℝ (Set.range q)) :=
  csInf_le (qVal_set_bddBelow K) ⟨q, hsub, rfl⟩

theorem area_le_qVal {K : Set Pt} (hK : Body K) : area K ≤ qVal K := by
  obtain ⟨q0, hq0⟩ := quadBox_encloses_of_isBounded hK.compact.isBounded
  unfold qVal
  refine le_csInf ⟨area (convexHull ℝ (Set.range q0)), q0, hq0, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact area_mono_of_isCompact hq ((Set.finite_range q).isCompact_convexHull (𝕜 := ℝ))

lemma qVal_pos_of_body {K : Set Pt} (hK : Body K) : 0 < qVal K :=
  lt_of_lt_of_le (area_pos_of_body hK) (area_le_qVal hK)

theorem qVal_mono {K L : Set Pt} (hKL : K ⊆ L) (hL : Bornology.IsBounded L) :
    qVal K ≤ qVal L := by
  obtain ⟨q0, hq0⟩ := quadBox_encloses_of_isBounded hL
  unfold qVal
  refine csInf_le_csInf (qVal_set_bddBelow K) ⟨area (convexHull ℝ (Set.range q0)), q0, hq0, rfl⟩ ?_
  rintro a ⟨q, hq, rfl⟩
  exact ⟨q, hKL.trans hq, rfl⟩

lemma qVal_mono_of_isCompact {K L : Set Pt} (hKL : K ⊆ L) (hL : IsCompact L) :
    qVal K ≤ qVal L :=
  qVal_mono hKL hL.isBounded

lemma qVal_mono_of_body {K L : Set Pt} (hKL : K ⊆ L) (hL : Body L) :
    qVal K ≤ qVal L :=
  qVal_mono hKL hL.compact.isBounded

lemma qVal_translate (b : Pt) (K : Set Pt) :
    qVal ((fun x : Pt => b + x) '' K) = qVal K := by
  have hEq : (fun x : Pt => b + x) '' K = affMap 1 b '' K :=
    Set.image_congr fun x _ => by simp [affMap, matMulPt_one]
  rw [hEq, qVal_affMap (by simp), Matrix.det_one, abs_one, one_mul]

theorem enclosure_vertex_dist_le {K : Set Pt} {o : Pt} {ρ M : ℝ}
    (hρ : 0 < ρ) (hball : Metric.closedBall o ρ ⊆ K)
    {m : ℕ} {v : Fin m → Pt} (hsub : K ⊆ convexHull ℝ (Set.range v))
    (harea : area (convexHull ℝ (Set.range v)) ≤ M) (i : Fin m) :
    dist (v i) o ≤ M / ρ := by
  have hM_nn : 0 ≤ M := le_trans (area_nonneg _) harea
  by_cases hvo : v i = o
  · rw [hvo, dist_self]
    exact div_nonneg hM_nn (le_of_lt hρ)
  · have hne : v i - o ≠ 0 := sub_ne_zero.mpr hvo
    obtain ⟨d, hd, a, ha⟩ := exists_pos_smul_unitVec hne
    let u : Pt := unitVec a
    have hu : dot2 u u = 1 := unitVec_dot_self a
    let w : Pt := rot90 u
    have hw : dot2 w w = 1 := by
      unfold w dot2 rot90
      unfold dot2 at hu
      linarith
    rcases abs_coord_le_one_of_dot2_eq_one hw with ⟨hw1, hw2⟩
    let p1 : Pt := o + ρ • w
    let p2 : Pt := o - ρ • w
    have hp1 : p1 ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, show p1 - o = ρ • w by simp [p1], Prod.norm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hρ]
      exact max_le (by nlinarith) (by nlinarith)
    have hp2 : p2 ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, show p2 - o = -(ρ • w) by simp [p2],
        norm_neg, Prod.norm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hρ]
      exact max_le (by nlinarith) (by nlinarith)
    have htri_sub : convexHull ℝ ({p1, p2, v i} : Set Pt) ⊆ convexHull ℝ (Set.range v) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro q hq
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact hsub hp1
      · exact hsub hp2
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
    have htri_area : area (convexHull ℝ ({p1, p2, v i} : Set Pt)) = ρ * d := by
      have h := area_triangle p1 p2 (v i)
      have hsub1 : p2 - p1 = (-2 * ρ) • w := by
        ext <;> simp [p1, p2] <;> ring
      have hsub2 : v i - p1 = d • u - ρ • w := by
        have hvi : v i = o + d • u := by
          have := congr_arg (fun z : Pt => o + z) ha
          simpa using this
        rw [hvi]
        ext <;> simp [p1]
      have hdet : det2 (p2 - p1) (v i - p1) = 2 * ρ * d := by
        rw [hsub1, hsub2, det2_smul_left, det2_sub_right, det2_smul_right, det2_smul_right,
          det2_self, mul_zero, sub_zero]
        have hwu : det2 w u = -1 := by
          simp only [w, det2_rot90_left, hu]
        rw [hwu]
        ring
      rw [hdet, abs_of_pos (by positivity)] at h
      linarith
    have hρd_le : ρ * d ≤ M := by
      calc
        ρ * d = area (convexHull ℝ ({p1, p2, v i} : Set Pt)) := htri_area.symm
        _ ≤ area (convexHull ℝ (Set.range v)) :=
          area_mono_of_isCompact htri_sub ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ))
        _ ≤ M := harea
    have hd_le : d ≤ M / ρ := (le_div_iff₀ hρ).mpr (by linarith)
    rcases abs_coord_le_one_of_dot2_eq_one hu with ⟨hu1, hu2⟩
    have hdist_le : dist (v i) o ≤ d := by
      rw [dist_eq_norm, ha, Prod.norm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hd]
      exact max_le (by nlinarith) (by nlinarith)
    exact le_trans hdist_le hd_le

private lemma continuous_sum_fin {m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (f : Fin m → X → Y) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin m, f i x) := by
  have h : ∀ s : Finset (Fin m), Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hf a).add ih
  exact h Finset.univ

private lemma tendsto_sum_fin {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {f : Fin m → ℕ → Y} {l : Fin m → Y}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i : Fin m, f i n) atTop (𝓝 (∑ i : Fin m, l i)) := by
  have h : ∀ s : Finset (Fin m),
      Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hf a).add ih
  exact h Finset.univ

lemma mem_convexHull_of_tendsto {m : ℕ} {v : ℕ → Fin m → Pt} {v₀ : Fin m → Pt}
    {x : ℕ → Pt} {x₀ : Pt}
    (hv : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hmem : ∀ n, x n ∈ convexHull ℝ (Set.range (v n))) :
    x₀ ∈ convexHull ℝ (Set.range v₀) := by
  choose w hw_nn hw_sum hw_eq using fun n => (mem_convexHull_range_iff (v n) (x n)).mp (hmem n)
  let Δ : Set (Fin m → ℝ) := { c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 }
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro c ⟨hc_nn, hc_sum⟩ i _
    refine ⟨hc_nn i, ?_⟩
    have := Finset.single_le_sum (fun k _ => hc_nn k) (Finset.mem_univ i)
    linarith
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { c : Fin m → ℝ | ∀ i, 0 ≤ c i } := by
      have hEq : { c : Fin m → ℝ | ∀ i, 0 ≤ c i } = ⋂ i : Fin m, { c | 0 ≤ c i } := by
        ext c; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { c : Fin m → ℝ | ∑ i, c i = 1 } :=
      isClosed_eq (continuous_sum_fin (fun i (c : Fin m → ℝ) => c i) (fun i => continuous_apply i))
        continuous_const
    exact h1.inter h2
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  obtain ⟨c, hcΔ, φ, hφ_mono, hφ_lim⟩ :=
    hΔ_comp.tendsto_subseq (fun n => ⟨hw_nn n, hw_sum n⟩)
  have hsum_lim : Tendsto (fun k => ∑ i : Fin m, w (φ k) i • v (φ k) i) atTop
      (𝓝 (∑ i : Fin m, c i • v₀ i)) := by
    refine tendsto_sum_fin (f := fun i k => w (φ k) i • v (φ k) i) (l := fun i => c i • v₀ i) fun i => ?_
    have hwi : Tendsto (fun k => w (φ k) i) atTop (𝓝 (c i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hφ_lim
    have hvi : Tendsto (fun k => v (φ k) i) atTop (𝓝 (v₀ i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (hv.comp hφ_mono.tendsto_atTop)
    exact hwi.smul hvi
  have hsum_eq : (fun k => ∑ i : Fin m, w (φ k) i • v (φ k) i) = fun k => x (φ k) := by
    funext k; exact hw_eq (φ k)
  rw [hsum_eq] at hsum_lim
  have hx_lim : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) := hx.comp hφ_mono.tendsto_atTop
  have heq : ∑ i : Fin m, c i • v₀ i = x₀ := tendsto_nhds_unique hsum_lim hx_lim
  exact (mem_convexHull_range_iff v₀ x₀).mpr ⟨c, hcΔ.1, hcΔ.2, heq⟩

theorem exists_subseq_enclosures_of_disk {L : ℕ → Set Pt} {o : Pt} {ρ M : ℝ}
    (hρ : 0 < ρ) (hball : ∀ n, Metric.closedBall o ρ ⊆ L n)
    (v : ℕ → Fin 4 → Pt)
    (hsub : ∀ n, L n ⊆ convexHull ℝ (Set.range (v n)))
    (harea : ∀ n, area (convexHull ℝ (Set.range (v n))) ≤ M) :
    ∃ (w : Fin 4 → Pt) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => v (φ k)) atTop (𝓝 w) := by
  let B : Set (Fin 4 → Pt) := Set.univ.pi (fun _ : Fin 4 => Metric.closedBall o (M / ρ))
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall o (M / ρ)
  have hvB : ∀ n, v n ∈ B := fun n i _ =>
    enclosure_vertex_dist_le hρ (hball n) (hsub n) (harea n) i
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hB_comp.tendsto_subseq hvB
  exact ⟨w, φ, hφ_mono, hφ_lim⟩

theorem exists_optimal_quad_enclosure {K : Set Pt} (hK : Body K) :
    ∃ v : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range v) ∧
      area (convexHull ℝ (Set.range v)) = qVal K := by
  rcases hK.nonempty_int with ⟨o, ho⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
  rcases ho with ⟨r, hr, hball_open⟩
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hball : Metric.closedBall o ρ ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball_open
  have hstep : ∀ n : ℕ, ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
      area (convexHull ℝ (Set.range q)) < qVal K + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨q0, hq0⟩ := quadBox_encloses_of_isBounded hK.compact.isBounded
    have hlt : qVal K < qVal K + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hne : { a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
        a = area (convexHull ℝ (Set.range q)) }.Nonempty :=
      ⟨area (convexHull ℝ (Set.range q0)), q0, hq0, rfl⟩
    have hlt' : sInf { a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
        a = area (convexHull ℝ (Set.range q)) } < qVal K + 1 / ((n : ℝ) + 1) := hlt
    obtain ⟨a, ⟨q, hq, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne hlt'
    exact ⟨q, hq, ha⟩
  choose v hv_sub hv_lt using hstep
  have hv_le : ∀ n, area (convexHull ℝ (Set.range (v n))) ≤ qVal K + 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hv_lt n]
  obtain ⟨w, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_enclosures_of_disk hρ (fun _ => hball) v hv_sub hv_le
  have hw_sub : K ⊆ convexHull ℝ (Set.range w) := fun x hx =>
    mem_convexHull_of_tendsto hφ_lim tendsto_const_nhds (fun k => hv_sub (φ k) hx)
  have harea_lim : Tendsto (fun k => area (convexHull ℝ (Set.range (v (φ k))))) atTop
      (𝓝 (area (convexHull ℝ (Set.range w)))) :=
    (area_convexHull_fin_continuous 4).continuousAt.tendsto.comp hφ_lim
  have hupper_lim : Tendsto (fun k : ℕ => qVal K + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (qVal K)) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add (hinv.comp hφ_mono.tendsto_atTop)
  have hq_lim : Tendsto (fun k => area (convexHull ℝ (Set.range (v (φ k))))) atTop (𝓝 (qVal K)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
      (fun k => qVal_le_of_enclosure (hv_sub (φ k)))
      (fun k => le_of_lt (hv_lt (φ k)))
  exact ⟨w, hw_sub, tendsto_nhds_unique harea_lim hq_lim⟩

private lemma fin4_ne_iff_three (i j : Fin 4) :
    j ≠ i ↔ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma trapezoid_encloses_sliced_simplex {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    { p : Pt | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ s ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1 } ⊆
      convexHull ℝ (Set.range ![(s, 0), (1, 0), (0, 1), (0, s)]) := by
  intro p ⟨hx, hy, hsle, hle1⟩
  rw [mem_convexHull_range_iff]
  set r : ℝ := p.1 + p.2
  have hr_pos : 0 < r := lt_of_lt_of_le hs0 hsle
  let lam : ℝ := (1 - r) / (1 - s)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨![p.1 / r * lam, p.1 / r * (1 - lam), p.2 / r * (1 - lam), p.2 / r * lam], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg (div_nonneg hx (le_of_lt hr_pos)) hlam0
    · exact mul_nonneg (div_nonneg hx (le_of_lt hr_pos)) (by linarith)
    · exact mul_nonneg (div_nonneg hy (le_of_lt hr_pos)) (by linarith)
    · exact mul_nonneg (div_nonneg hy (le_of_lt hr_pos)) hlam0
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum : p.1 / r * lam + p.1 / r * (1 - lam) + p.2 / r * (1 - lam) + p.2 / r * lam =
        (p.1 + p.2) / r := by ring
    rw [hsum, div_self (ne_of_gt hr_pos)]
  · have hls : lam * s + (1 - lam) = r := by
      simp only [lam]
      field_simp [show (1 : ℝ) - s ≠ 0 by linarith]
      ring
    ext
    · simp only [Fin.sum_univ_four, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      have h1 : p.1 / r * lam * s + p.1 / r * (1 - lam) * 1 = p.1 / r * (lam * s + (1 - lam)) := by
        ring
      rw [h1, hls, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
    · simp only [Fin.sum_univ_four, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
      have h1 : p.2 / r * (1 - lam) * 1 + p.2 / r * lam * s = p.2 / r * (lam * s + (1 - lam)) := by
        ring
      rw [h1, hls, div_mul_cancel₀ _ (ne_of_gt hr_pos)]

private lemma area_trapezoid_lt_half {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    area (convexHull ℝ (Set.range ![(s, 0), (1, 0), (0, 1), (0, s)])) < 1 / 2 := by
  have hrange : Set.range ![(s, 0), (1, 0), (0, 1), (0, s)] =
      {((s, 0) : Pt), (1, 0), (0, 1), (0, s)} := by
    ext p
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [hrange]
  have hq := area_quad_ccw ((s, 0) : Pt) (1, 0) (0, 1) (0, s)
    (by simp [det2]; linarith) (by simp [det2]; nlinarith)
    (by simp [det2]; linarith) (by simp [det2]; nlinarith)
  simp only [det2] at hq
  nlinarith

private lemma cut_triangle_corner_lt {K : Set Pt} (hK : Body K) {a b c : Pt}
    (hsub : K ⊆ convexHull ℝ ({a, b, c} : Set Pt)) (ha : a ∉ K)
    (hdet : det2 (b - a) (c - a) ≠ 0) :
    qVal K < area (convexHull ℝ ({a, b, c} : Set Pt)) := by
  let u : Pt := b - a
  let v : Pt := c - a
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, v.1; u.2, v.2]
  have hMdet : M.det = det2 u v := by simp [M, Matrix.det_fin_two, det2]; ring
  have hM : M.det ≠ 0 := by rwa [hMdet]
  have himg : affMap M a '' ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) = {a, b, c} := by
    ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext <;> simp [affMap, matMulPt, M]
      · right; left; ext <;> simp [affMap, matMulPt, M, u]
      · right; right; ext <;> simp [affMap, matMulPt, M, v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 0), Or.inl rfl, by ext <;> simp [affMap, matMulPt, M]⟩
      · exact ⟨(1, 0), Or.inr (Or.inl rfl), by ext <;> simp [affMap, matMulPt, M, u]⟩
      · exact ⟨(0, 1), Or.inr (Or.inr rfl), by ext <;> simp [affMap, matMulPt, M, v]⟩
  have hhull : convexHull ℝ ({a, b, c} : Set Pt) = affMap M a '' stdSimplex2 := by
    rw [← himg, ← affMap_image_convexHull, convexHull_stdSimplex2]
  let fInv : Pt → Pt := affMap M⁻¹ (-matMulPt M⁻¹ a)
  let K0 : Set Pt := fInv '' K
  have hK0_comp : IsCompact K0 := hK.compact.image (continuous_affMap _ _)
  have hK0_ne : K0.Nonempty := (hK.nonempty_int.mono interior_subset).image fInv
  have hK0_sub : K0 ⊆ stdSimplex2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ affMap M a '' stdSimplex2 := hhull ▸ hsub hx
    rcases hx' with ⟨y, hy, rfl⟩
    simpa [fInv, affMap_inv_left hM a] using hy
  have h0_not_K0 : ((0 : ℝ), (0 : ℝ)) ∉ K0 := by
    rintro ⟨x, hx, hx0⟩
    apply ha
    have hEq := congr_arg (affMap M a) hx0
    have ha0 : affMap M a (0, 0) = a := by ext <;> simp [affMap, matMulPt, M]
    rw [affMap_inv_right hM a, ha0] at hEq
    rwa [← hEq]
  have hcont_sum : Continuous (fun p : Pt => p.1 + p.2) := continuous_fst.add continuous_snd
  obtain ⟨pmin, hpmin, hmin⟩ := hK0_comp.exists_isMinOn hK0_ne hcont_sum.continuousOn
  have ht_pos : 0 < pmin.1 + pmin.2 := by
    rcases hK0_sub hpmin with ⟨h1, h2, _⟩
    by_contra hle
    push Not at hle
    have hp0 : pmin = (0, 0) := by ext <;> linarith
    exact h0_not_K0 (hp0 ▸ hpmin)
  let s : ℝ := min (pmin.1 + pmin.2) (1 / 2)
  have hs0 : 0 < s := lt_min ht_pos (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let q0 : Fin 4 → Pt := ![(s, 0), (1, 0), (0, 1), (0, s)]
  have hK0_trap : K0 ⊆ convexHull ℝ (Set.range q0) := by
    intro p hp
    apply trapezoid_encloses_sliced_simplex hs0 hs1
    rcases hK0_sub hp with ⟨hp1, hp2, hp3⟩
    exact ⟨hp1, hp2, le_trans (min_le_left _ _) (hmin hp), hp3⟩
  let q : Fin 4 → Pt := fun k => affMap M a (q0 k)
  have hK_eq : K = affMap M a '' K0 := by
    ext x
    constructor
    · intro hx; exact ⟨fInv x, ⟨x, hx, rfl⟩, affMap_inv_right hM a x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [affMap_inv_right hM a]
  have hrange_q : Set.range q = affMap M a '' Set.range q0 := by
    ext p; simp [q]
  have hK_sub_q : K ⊆ convexHull ℝ (Set.range q) := by
    rw [hK_eq, hrange_q, ← affMap_image_convexHull]
    exact Set.image_mono hK0_trap
  have hq_area : area (convexHull ℝ (Set.range q)) < area (convexHull ℝ ({a, b, c} : Set Pt)) := by
    rw [hrange_q, ← affMap_image_convexHull, area_affMap, hhull, area_affMap, area_stdSimplex2]
    exact mul_lt_mul_of_pos_left (area_trapezoid_lt_half hs0 hs1) (abs_pos.mpr hM)
  exact lt_of_le_of_lt (qVal_le_of_enclosure hK_sub_q) hq_area

theorem optimal_quad_no_redundant_vertex {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K) {v : Fin 4 → Pt}
    (hsub : K ⊆ convexHull ℝ (Set.range v))
    (harea : area (convexHull ℝ (Set.range v)) = qVal K) (i : Fin 4) :
    v i ∉ convexHull ℝ (v '' {j : Fin 4 | j ≠ i}) := by
  intro hmem
  let a : Pt := v (i + 1)
  let b : Pt := v (i + 2)
  let c : Pt := v (i + 3)
  have himg : v '' {j : Fin 4 | j ≠ i} = {a, b, c} := by
    ext p
    simp only [mem_image, mem_ofPred_eq, fin4_ne_iff_three, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨i + 1, Or.inl rfl, rfl⟩
      · exact ⟨i + 2, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨i + 3, Or.inr (Or.inr rfl), rfl⟩
  rw [himg] at hmem
  have hhull_eq : convexHull ℝ (Set.range v) = convexHull ℝ ({a, b, c} : Set Pt) := by
    refine subset_antisymm ?_ ?_
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; exact hmem
      · have hj3 := (fin4_ne_iff_three i j).mp hji
        rcases hj3 with rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (by simp [a])
        · exact subset_convexHull ℝ _ (by simp [b])
        · exact subset_convexHull ℝ _ (by simp [c])
    · refine convexHull_mono ?_
      intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨i + 1, rfl⟩
      · exact ⟨i + 2, rfl⟩
      · exact ⟨i + 3, rfl⟩
  rw [hhull_eq] at hsub harea
  have htri_pos : 0 < area (convexHull ℝ ({a, b, c} : Set Pt)) := by
    linarith [area_pos_of_body hK]
  have hdet_ne : det2 (b - a) (c - a) ≠ 0 := by
    intro h0
    have h2 := area_triangle a b c
    rw [h0, abs_zero] at h2
    linarith
  have hnot_all : ¬ (a ∈ K ∧ b ∈ K ∧ c ∈ K) := by
    rintro ⟨haK, hbK, hcK⟩
    have htri_sub : convexHull ℝ ({a, b, c} : Set Pt) ⊆ K := by
      refine convexHull_min ?_ hK.convex
      intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hle := area_mono_of_body htri_sub hK
    linarith
  by_cases ha : a ∉ K
  · have := cut_triangle_corner_lt hK hsub ha hdet_ne
    linarith
  · push Not at ha
    by_cases hb : b ∉ K
    · have hset : ({a, b, c} : Set Pt) = {b, c, a} := by ext p; simp; tauto
      have hdet' : det2 (c - b) (a - b) ≠ 0 := by rwa [det2_cyclic_rev]
      rw [hset] at hsub harea
      have := cut_triangle_corner_lt hK hsub hb hdet'
      linarith
    · push Not at hb
      have hc : c ∉ K := fun hcK => hnot_all ⟨ha, hb, hcK⟩
      have hset : ({a, b, c} : Set Pt) = {c, a, b} := by ext p; simp; tauto
      have hdet' : det2 (a - c) (b - c) ≠ 0 := by
        have hEq : det2 (a - c) (b - c) = det2 (b - a) (c - a) := by
          unfold det2; simp; ring
        rwa [hEq]
      rw [hset] at hsub harea
      have := cut_triangle_corner_lt hK hsub hc hdet'
      linarith

private lemma mem_convexHull_pair_of_det2_eq_zero {a b c : Pt}
    (h : det2 (b - a) (c - a) = 0) :
    a ∈ convexHull ℝ ({b, c} : Set Pt) ∨
    b ∈ convexHull ℝ ({a, c} : Set Pt) ∨
    c ∈ convexHull ℝ ({a, b} : Set Pt) := by
  by_cases hab : b = a
  · left
    subst hab
    exact subset_convexHull ℝ _ (by simp)
  · have hu : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hu2 : 0 < dot2 (b - a) (b - a) := by
      unfold dot2
      by_contra hle
      push Not at hle
      have h1 : (b - a).1 = 0 := by nlinarith [sq_nonneg (b - a).1, sq_nonneg (b - a).2]
      have h2 : (b - a).2 = 0 := by nlinarith [sq_nonneg (b - a).1, sq_nonneg (b - a).2]
      exact hu (Prod.ext h1 h2)
    let t : ℝ := dot2 (b - a) (c - a) / dot2 (b - a) (b - a)
    have hcol : c - a = t • (b - a) := by
      have hdet0 : (b - a).1 * (c - a).2 - (b - a).2 * (c - a).1 = 0 := by
        simpa [det2] using h
      have hne : (b - a).1 * (b - a).1 + (b - a).2 * (b - a).2 ≠ 0 := by
        simpa [dot2] using ne_of_gt hu2
      have hnum1 : ((b - a).1 * (c - a).1 + (b - a).2 * (c - a).2) * (b - a).1 =
          (c - a).1 * ((b - a).1 * (b - a).1 + (b - a).2 * (b - a).2) := by
        linear_combination (b - a).2 * hdet0
      have hnum2 : ((b - a).1 * (c - a).1 + (b - a).2 * (c - a).2) * (b - a).2 =
          (c - a).2 * ((b - a).1 * (b - a).1 + (b - a).2 * (b - a).2) := by
        linear_combination -(b - a).1 * hdet0
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, t, dot2]
        rw [div_mul_eq_mul_div, hnum1, mul_div_cancel_right₀ _ hne]
      · simp only [Prod.smul_snd, smul_eq_mul, t, dot2]
        rw [div_mul_eq_mul_div, hnum2, mul_div_cancel_right₀ _ hne]
    have hc_eq : c = (1 - t) • a + t • b := by
      ext
      · have h1 := congr_arg Prod.fst hcol
        simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith
      · have h2 := congr_arg Prod.snd hcol
        simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith
    by_cases ht0 : t ≤ 0
    · left
      have hden : 0 < 1 - t := by linarith
      have ha_eq : a = (-t / (1 - t)) • b + (1 / (1 - t)) • c := by
        rw [hc_eq]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [ne_of_gt hden] <;> ring
      rw [ha_eq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (div_nonneg (by linarith) (le_of_lt hden))
        (div_nonneg zero_le_one (le_of_lt hden))
        (by field_simp [ne_of_gt hden]; ring)
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · right; right
        rw [hc_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) (le_of_lt ht0) (by ring)
      · right; left
        push Not at ht1
        have hb_eq : b = ((t - 1) / t) • a + (1 / t) • c := by
          rw [hc_eq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [ne_of_gt ht0] <;> ring
        rw [hb_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith) (le_of_lt ht0))
          (div_nonneg zero_le_one (le_of_lt ht0))
          (by field_simp [ne_of_gt ht0]; ring)

private lemma det2_ne_zero_of_no_redundant {v : Fin 4 → Pt}
    (hno : ∀ i : Fin 4, v i ∉ convexHull ℝ (v '' {j : Fin 4 | j ≠ i}))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det2 (v j - v i) (v k - v i) ≠ 0 := by
  intro h0
  rcases mem_convexHull_pair_of_det2_eq_zero h0 with h1 | h2 | h3
  · apply hno i
    refine convexHull_mono ?_ h1
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨j, hij.symm, rfl⟩
    · exact ⟨k, hik.symm, rfl⟩
  · apply hno j
    refine convexHull_mono ?_ h2
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨i, hij, rfl⟩
    · exact ⟨k, hjk.symm, rfl⟩
  · apply hno k
    refine convexHull_mono ?_ h3
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨i, hik, rfl⟩
    · exact ⟨j, hjk, rfl⟩

private lemma exists_strict_ccw_reordering_of_pos {v : Fin 4 → Pt}
    (hno : ∀ i : Fin 4, v i ∉ convexHull ℝ (v '' {j : Fin 4 | j ≠ i}))
    (hΔ : 0 < det2 (v 1 - v 0) (v 2 - v 0)) :
    ∃ σ : Fin 4 ≃ Fin 4, ∀ i : Fin 4,
      0 < det2 (v (σ (i + 1)) - v (σ i)) (v (σ (i + 2)) - v (σ (i + 1))) := by
  let a : Pt := v 0
  let b : Pt := v 1
  let c : Pt := v 2
  let d : Pt := v 3
  let Δ : ℝ := det2 (b - a) (c - a)
  let s1 : ℝ := det2 (b - a) (d - a)
  let s2 : ℝ := det2 (c - b) (d - b)
  let s3 : ℝ := det2 (a - c) (d - c)
  have hs1_ne : s1 ≠ 0 := det2_ne_zero_of_no_redundant hno (by decide) (by decide) (by decide)
  have hs2_ne : s2 ≠ 0 := det2_ne_zero_of_no_redundant hno (by decide) (by decide) (by decide)
  have hs3_ne : s3 ≠ 0 := det2_ne_zero_of_no_redundant hno (by decide) (by decide) (by decide)
  have hsum : s1 + s2 + s3 = Δ := by unfold s1 s2 s3 Δ det2; simp; ring
  have hbary : s2 • a + s3 • b + s1 • c = Δ • d := by
    ext <;> simp only [s1, s2, s3, Δ, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  have hmem3 : ∀ (i j k l : Fin 4) (c1 c2 c3 : ℝ),
      j ≠ i → k ≠ i → l ≠ i → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → c1 + c2 + c3 = 1 →
      c1 • v j + c2 • v k + c3 • v l = v i → False := by
    intro i j k l c1 c2 c3 hji hki hli hc1 hc2 hc3 hcsum hceq
    apply hno i
    have hsub : Set.range ![v j, v k, v l] ⊆ v '' {m : Fin 4 | m ≠ i} := by
      rintro _ ⟨r, rfl⟩
      fin_cases r
      · exact ⟨j, hji, rfl⟩
      · exact ⟨k, hki, rfl⟩
      · exact ⟨l, hli, rfl⟩
    refine convexHull_mono hsub ?_
    rw [mem_convexHull_range_iff]
    refine ⟨![c1, c2, c3], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> assumption
    · simpa [Fin.sum_univ_three, add_assoc] using hcsum
    · simpa [Fin.sum_univ_three, add_assoc] using hceq
  have hnot_all_pos : ¬ (0 < s1 ∧ 0 < s2 ∧ 0 < s3) := by
    rintro ⟨h1, h2, h3⟩
    have hΔ' : 0 < Δ := hΔ
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ'
    refine hmem3 3 0 1 2 (s2 / Δ) (s3 / Δ) (s1 / Δ) (by decide) (by decide) (by decide)
      (div_nonneg (le_of_lt h2) (le_of_lt hΔ')) (div_nonneg (le_of_lt h3) (le_of_lt hΔ'))
      (div_nonneg (le_of_lt h1) (le_of_lt hΔ'))
      (by rw [← add_div, ← add_div, show s2 + s3 + s1 = Δ by linarith, div_self hΔ_ne]) ?_
    have h1' := congr_arg (fun z : Pt => Δ⁻¹ • z) hbary
    have hinv : Δ⁻¹ * Δ = 1 := inv_mul_cancel₀ hΔ_ne
    simp only [smul_add, smul_smul, hinv, one_smul] at h1'
    simpa [a, b, c, d, div_eq_inv_mul] using h1'
  have hnot_1pos : ¬ (0 < s1 ∧ s2 < 0 ∧ s3 < 0) := by
    rintro ⟨h1, h2, h3⟩
    have hrearr : (-s2) • a + (-s3) • b + Δ • d = s1 • c := by
      ext
      · have h := congr_arg Prod.fst hbary
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h ⊢; linarith
      · have h := congr_arg Prod.snd hbary
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h ⊢; linarith
    refine hmem3 2 0 1 3 (-s2 / s1) (-s3 / s1) (Δ / s1) (by decide) (by decide) (by decide)
      (div_nonneg (by linarith) (le_of_lt h1)) (div_nonneg (by linarith) (le_of_lt h1))
      (div_nonneg (le_of_lt hΔ) (le_of_lt h1))
      (by field_simp [ne_of_gt h1]; linarith) ?_
    have h1' := congr_arg (fun z : Pt => s1⁻¹ • z) hrearr
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt h1), one_smul] at h1'
    simpa [a, b, c, d, div_eq_inv_mul] using h1'
  have hnot_2pos : ¬ (s1 < 0 ∧ 0 < s2 ∧ s3 < 0) := by
    rintro ⟨h1, h2, h3⟩
    have hrearr : (-s3) • b + (-s1) • c + Δ • d = s2 • a := by
      ext
      · have h := congr_arg Prod.fst hbary
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h ⊢; linarith
      · have h := congr_arg Prod.snd hbary
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h ⊢; linarith
    refine hmem3 0 1 2 3 (-s3 / s2) (-s1 / s2) (Δ / s2) (by decide) (by decide) (by decide)
      (div_nonneg (by linarith) (le_of_lt h2)) (div_nonneg (by linarith) (le_of_lt h2))
      (div_nonneg (le_of_lt hΔ) (le_of_lt h2))
      (by field_simp [ne_of_gt h2]; linarith) ?_
    have h1' := congr_arg (fun z : Pt => s2⁻¹ • z) hrearr
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt h2), one_smul] at h1'
    simpa [a, b, c, d, div_eq_inv_mul] using h1'
  have hnot_3pos : ¬ (s1 < 0 ∧ s2 < 0 ∧ 0 < s3) := by
    rintro ⟨h1, h2, h3⟩
    have hrearr : (-s2) • a + (-s1) • c + Δ • d = s3 • b := by
      ext
      · have h := congr_arg Prod.fst hbary
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h ⊢; linarith
      · have h := congr_arg Prod.snd hbary
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h ⊢; linarith
    refine hmem3 1 0 2 3 (-s2 / s3) (-s1 / s3) (Δ / s3) (by decide) (by decide) (by decide)
      (div_nonneg (by linarith) (le_of_lt h3)) (div_nonneg (by linarith) (le_of_lt h3))
      (div_nonneg (le_of_lt hΔ) (le_of_lt h3))
      (by field_simp [ne_of_gt h3]; linarith) ?_
    have h1' := congr_arg (fun z : Pt => s3⁻¹ • z) hrearr
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt h3), one_smul] at h1'
    simpa [a, b, c, d, div_eq_inv_mul] using h1'
  rcases lt_or_gt_of_ne hs1_ne with h1 | h1 <;>
    rcases lt_or_gt_of_ne hs2_ne with h2 | h2 <;>
    rcases lt_or_gt_of_ne hs3_ne with h3 | h3
  · exfalso; linarith
  · exact False.elim (hnot_3pos ⟨h1, h2, h3⟩)
  · exact False.elim (hnot_2pos ⟨h1, h2, h3⟩)
  · refine ⟨(Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 3), fun i => ?_⟩
    fin_cases i
    · change 0 < det2 (d - a) (b - d)
      have : det2 (d - a) (b - d) = -s1 := by unfold s1 det2; simp; ring
      linarith
    · change 0 < det2 (b - d) (c - b)
      have : det2 (b - d) (c - b) = s2 := by unfold s2 det2; simp; ring
      linarith
    · change 0 < det2 (c - b) (a - c)
      have : det2 (c - b) (a - c) = Δ := by unfold Δ det2; simp; ring
      linarith
    · change 0 < det2 (a - c) (d - a)
      have : det2 (a - c) (d - a) = s3 := by unfold s3 det2; simp; ring
      linarith
  · exact False.elim (hnot_1pos ⟨h1, h2, h3⟩)
  · refine ⟨Equiv.swap (2 : Fin 4) 3, fun i => ?_⟩
    fin_cases i
    · change 0 < det2 (b - a) (d - b)
      have : det2 (b - a) (d - b) = s1 := by unfold s1 det2; simp; ring
      linarith
    · change 0 < det2 (d - b) (c - d)
      have : det2 (d - b) (c - d) = -s2 := by unfold s2 det2; simp; ring
      linarith
    · change 0 < det2 (c - d) (a - c)
      have : det2 (c - d) (a - c) = s3 := by unfold s3 det2; simp; ring
      linarith
    · change 0 < det2 (a - c) (b - a)
      have : det2 (a - c) (b - a) = Δ := by unfold Δ det2; simp; ring
      linarith
  · refine ⟨Equiv.refl (Fin 4), fun i => ?_⟩
    fin_cases i
    · change 0 < det2 (b - a) (c - b)
      have : det2 (b - a) (c - b) = Δ := by unfold Δ det2; simp; ring
      linarith
    · change 0 < det2 (c - b) (d - c)
      have : det2 (c - b) (d - c) = s2 := by unfold s2 det2; simp; ring
      linarith
    · change 0 < det2 (d - c) (a - d)
      have : det2 (d - c) (a - d) = -s3 := by unfold s3 det2; simp; ring
      linarith
    · change 0 < det2 (a - d) (b - a)
      have : det2 (a - d) (b - a) = s1 := by unfold s1 det2; simp; ring
      linarith
  · exact False.elim (hnot_all_pos ⟨h1, h2, h3⟩)

theorem exists_strict_ccw_reordering {v : Fin 4 → Pt}
    (hno : ∀ i : Fin 4, v i ∉ convexHull ℝ (v '' {j : Fin 4 | j ≠ i})) :
    ∃ σ : Fin 4 ≃ Fin 4, ∀ i : Fin 4,
      0 < det2 (v (σ (i + 1)) - v (σ i)) (v (σ (i + 2)) - v (σ (i + 1))) := by
  have hne : det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 :=
    det2_ne_zero_of_no_redundant hno (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let τ : Fin 4 ≃ Fin 4 := Equiv.swap (1 : Fin 4) 2
    have hno' : ∀ i : Fin 4, (v ∘ τ) i ∉ convexHull ℝ ((v ∘ τ) '' {j : Fin 4 | j ≠ i}) := by
      intro i hi
      apply hno (τ i)
      have himg : (v ∘ τ) '' {j : Fin 4 | j ≠ i} = v '' {k : Fin 4 | k ≠ τ i} := by
        ext p
        simp only [mem_image, mem_ofPred_eq, Function.comp_apply]
        constructor
        · rintro ⟨j, hji, rfl⟩
          exact ⟨τ j, fun h => hji (τ.injective h), rfl⟩
        · rintro ⟨k, hki, rfl⟩
          refine ⟨τ.symm k, fun h => hki ?_, by simp⟩
          simpa using congr_arg τ h
      rwa [himg] at hi
    have hpos' : 0 < det2 ((v ∘ τ) 1 - (v ∘ τ) 0) ((v ∘ τ) 2 - (v ∘ τ) 0) := by
      have h1 : det2 (v 2 - v 0) (v 1 - v 0) = -det2 (v 1 - v 0) (v 2 - v 0) := det2_antisymm _ _
      simp only [Function.comp_apply, τ]
      change 0 < det2 (v 2 - v 0) (v 1 - v 0)
      linarith
    obtain ⟨σ, hσ⟩ := exists_strict_ccw_reordering_of_pos hno' hpos'
    exact ⟨σ.trans τ, hσ⟩
  · exact exists_strict_ccw_reordering_of_pos hno hpos

theorem exists_strict_ccw_optimal_quad_enclosure {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K) :
    ∃ w : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range w) ∧
      area (convexHull ℝ (Set.range w)) = qVal K ∧
      ∀ i : Fin 4, 0 < det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) := by
  obtain ⟨v, hsub, harea⟩ := exists_optimal_quad_enclosure hK
  have hno := optimal_quad_no_redundant_vertex hK hlt hsub harea
  obtain ⟨σ, hσ⟩ := exists_strict_ccw_reordering hno
  refine ⟨v ∘ σ, ?_, ?_, hσ⟩
  · rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem strict_ccw_of_ccw_optimal_quad_enclosure {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K) {w : Fin 4 → Pt}
    (hsub : K ⊆ convexHull ℝ (Set.range w))
    (harea : area (convexHull ℝ (Set.range w)) = qVal K)
    (hccw : ∀ i : Fin 4, 0 ≤ det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1))) :
    ∀ i : Fin 4, 0 < det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) := by
  have hno := optimal_quad_no_redundant_vertex hK hlt hsub harea
  intro i
  have hne : det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) ≠ 0 := by
    have hEq : det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) =
        det2 (w (i + 1) - w i) (w (i + 2) - w i) := by
      unfold det2; simp; ring
    rw [hEq]
    have h1 : i ≠ i + 1 := by fin_cases i <;> decide
    have h2 : i ≠ i + 2 := by fin_cases i <;> decide
    have h3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    exact det2_ne_zero_of_no_redundant hno h1 h2 h3
  exact lt_of_le_of_ne (hccw i) (Ne.symm hne)

theorem limit_enclosure_strict_ccw {K : Set Pt} (hK : Body K) (hlt : area K < qVal K)
    {v : ℕ → Fin 4 → Pt} {w : Fin 4 → Pt} (hv : Tendsto v atTop (𝓝 w))
    (hccw : ∀ n (i : Fin 4), 0 ≤ det2 (v n (i + 1) - v n i) (v n (i + 2) - v n (i + 1)))
    (hsub : K ⊆ convexHull ℝ (Set.range w))
    (harea : area (convexHull ℝ (Set.range w)) = qVal K) :
    ∀ i : Fin 4, 0 < det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) := by
  refine strict_ccw_of_ccw_optimal_quad_enclosure hK hlt hsub harea fun i => ?_
  have hcont : Continuous (fun q : Fin 4 → Pt =>
      det2 (q (i + 1) - q i) (q (i + 2) - q (i + 1))) := by
    unfold det2
    fun_prop
  have hlim := hcont.continuousAt.tendsto.comp hv
  exact ge_of_tendsto' hlim fun n => hccw n i

/-! ### 4. Triangle Normalization and Blaschke Selection -/

/-- The unit circle `{u : Pt | dot2 u u = 1}` in `ℝ²`. -/
def unitCircle : Set Pt := { u : Pt | dot2 u u = 1 }

lemma isCompact_unitCircle : IsCompact unitCircle := by
  have hcl : IsClosed unitCircle :=
    isClosed_eq (by unfold dot2; fun_prop) continuous_const
  have hsub : unitCircle ⊆ Metric.closedBall (0 : Pt) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    rcases abs_coord_le_one_of_dot2_eq_one hu with ⟨h1, h2⟩
    simpa [Real.norm_eq_abs] using max_le h1 h2
  exact (isCompact_closedBall (0 : Pt) 1).of_isClosed_subset hcl hsub

theorem exists_triangle_normalized {K : Set Pt} (hK : Body K) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt),
      M.det ≠ 0 ∧
      Body (affMap M b '' K) ∧
      stdSimplex2 ⊆ affMap M b '' K ∧
      affMap M b '' K ⊆ { p : Pt | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |1 - p.1 - p.2| ≤ 1 } ∧
      qVal (affMap M b '' K) / area (affMap M b '' K) = qVal K / area K := by
  obtain ⟨v, hvK, hvMax⟩ := exists_max_inscribed_triangle hK
  have hm3_pos : 0 < mVal 3 K := mVal_pos_of_body hK (by norm_num)
  have hrange : Set.range v = {v 0, v 1, v 2} := by
    ext p
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have htri : |det2 (v 1 - v 0) (v 2 - v 0)| = 2 * mVal 3 K := by
    rw [← hvMax, hrange, area_triangle]
  let u : Pt := v 1 - v 0
  let w : Pt := v 2 - v 0
  let M0 : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, w.1; u.2, w.2]
  have hM0det : M0.det = det2 u w := by simp [M0, Matrix.det_fin_two, det2]; ring
  have hM0_ne : M0.det ≠ 0 := by
    intro h0
    rw [hM0det] at h0
    rw [h0, abs_zero] at htri
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := M0⁻¹
  let b : Pt := -matMulPt M (v 0)
  have hMdet : M.det = M0.det⁻¹ := by
    simp [M, Matrix.det_nonsing_inv]
  have hM_ne : M.det ≠ 0 := by
    rw [hMdet]
    exact inv_ne_zero hM0_ne
  let K' : Set Pt := affMap M b '' K
  have hK' : Body K' := hK.image_affMap hM_ne b
  have hmap0 : affMap M b (v 0) = (0, 0) := by
    have h0 : affMap M0 (v 0) (0, 0) = v 0 := by ext <;> simp [affMap, matMulPt, M0]
    rw [← h0]
    exact affMap_inv_left hM0_ne (v 0) (0, 0)
  have hmap1 : affMap M b (v 1) = (1, 0) := by
    have h1 : affMap M0 (v 0) (1, 0) = v 1 := by ext <;> simp [affMap, matMulPt, M0, u]
    rw [← h1]
    exact affMap_inv_left hM0_ne (v 0) (1, 0)
  have hmap2 : affMap M b (v 2) = (0, 1) := by
    have h2 : affMap M0 (v 0) (0, 1) = v 2 := by ext <;> simp [affMap, matMulPt, M0, w]
    rw [← h2]
    exact affMap_inv_left hM0_ne (v 0) (0, 1)
  have h0K' : ((0 : ℝ), (0 : ℝ)) ∈ K' := ⟨v 0, hvK 0, hmap0⟩
  have h1K' : ((1 : ℝ), (0 : ℝ)) ∈ K' := ⟨v 1, hvK 1, hmap1⟩
  have h2K' : ((0 : ℝ), (1 : ℝ)) ∈ K' := ⟨v 2, hvK 2, hmap2⟩
  have hSimp : stdSimplex2 ⊆ K' := by
    rw [← convexHull_stdSimplex2]
    refine convexHull_min ?_ hK'.convex
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hm3_K' : mVal 3 K' = 1 / 2 := by
    rw [mVal_affMap 3 hM_ne b K, hMdet, abs_inv, hM0det, htri]
    field_simp [ne_of_gt hm3_pos]
  have htri_le : ∀ a b c : Pt, a ∈ K' → b ∈ K' → c ∈ K' → |det2 (b - a) (c - a)| ≤ 1 := by
    intro a b c ha hb hc
    let q : Fin 3 → Pt := ![a, b, c]
    have hq : ∀ i, q i ∈ K' := by
      intro i; fin_cases i <;> assumption
    have hr : Set.range q = {a, b, c} := by
      ext p
      simp only [mem_range, mem_insert_iff, mem_singleton_iff, q]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hle := le_mVal_of_inscribed hK' q hq
    rw [hr, hm3_K'] at hle
    linarith [area_triangle a b c]
  have hBox : K' ⊆ { p : Pt | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |1 - p.1 - p.2| ≤ 1 } := by
    intro p hp
    have h1 := htri_le (0, 0) (0, 1) p h0K' h2K' hp
    have h2 := htri_le (0, 0) (1, 0) p h0K' h1K' hp
    have h3 := htri_le (1, 0) (0, 1) p h1K' h2K' hp
    have hd1 : |det2 ((0, 1) - (0, 0)) (p - (0, 0))| = |p.1| := by
      simp [det2]
    have hd2 : |det2 ((1, 0) - (0, 0)) (p - (0, 0))| = |p.2| := by
      simp [det2]
    have hd3 : |det2 ((0, 1) - (1, 0)) (p - (1, 0))| = |1 - p.1 - p.2| := by
      have : det2 ((0, 1) - (1, 0)) (p - (1, 0)) = 1 - p.1 - p.2 := by
        simp [det2]; ring
      rw [this]
    exact ⟨by rwa [hd1] at h1, by rwa [hd2] at h2, by rwa [hd3] at h3⟩
  have hratio : qVal K' / area K' = qVal K / area K := by
    rw [qVal_affMap hM_ne b K, area_affMap M b K,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hM_ne)]
  exact ⟨M, b, hM_ne, hK', hSimp, hBox, hratio⟩

theorem qVal_div_area_le_eight {K : Set Pt} (hK : Body K) : qVal K / area K ≤ 8 := by
  obtain ⟨M, b, _, hK', hSimp, hBox, hratio⟩ := exists_triangle_normalized hK
  rw [← hratio]
  let K' : Set Pt := affMap M b '' K
  have harea_ge : 1 / 2 ≤ area K' := by
    rw [← area_stdSimplex2]
    exact area_mono_of_body hSimp hK'
  let q : Fin 4 → Pt := ![(-1, -1), (1, -1), (1, 1), (-1, 1)]
  have hK'_sub : K' ⊆ convexHull ℝ (Set.range q) := by
    intro p hp
    apply box_subset_convexHull_corners zero_le_one
    rcases hBox hp with ⟨h1, h2, _⟩
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hq_area : area (convexHull ℝ (Set.range q)) = 4 := by
    have hrange : Set.range q = {((-1, -1) : Pt), (1, -1), (1, 1), (-1, 1)} := by
      ext p
      simp only [mem_range, mem_insert_iff, mem_singleton_iff, q]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    rw [hrange]
    have h := area_quad_ccw ((-1, -1) : Pt) (1, -1) (1, 1) (-1, 1)
      (by norm_num [det2]) (by norm_num [det2]) (by norm_num [det2]) (by norm_num [det2])
    simp only [det2] at h
    linarith
  have hqVal_le : qVal K' ≤ 4 := by
    rw [← hq_area]
    exact qVal_le_of_enclosure hK'_sub
  have harea_pos : 0 < area K' := area_pos_of_body hK'
  rw [div_le_iff₀ harea_pos]
  linarith

theorem qVal_div_area_bddAbove :
    BddAbove { r : ℝ | ∃ K : Set Pt, Body K ∧ r = qVal K / area K } := by
  refine ⟨8, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact qVal_div_area_le_eight hK

private lemma abs_suppFun_le_two_of_box {K : Set Pt} (hK : Body K)
    (hBox : K ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) {u : Pt} (hu : u ∈ unitCircle) :
    suppFun K u ∈ Set.Icc (-2 : ℝ) 2 := by
  rcases abs_coord_le_one_of_dot2_eq_one hu with ⟨hu1, hu2⟩
  have hne : K.Nonempty := hK.nonempty_int.mono interior_subset
  have hbound : ∀ x ∈ K, |dot2 u x| ≤ 2 := by
    intro x hx
    rcases hBox hx with ⟨hx1, hx2⟩
    have hax1 : |x.1| ≤ 1 := abs_le.mpr hx1
    have hax2 : |x.2| ≤ 1 := abs_le.mpr hx2
    unfold dot2
    calc
      |u.1 * x.1 + u.2 * x.2| ≤ |u.1 * x.1| + |u.2 * x.2| := abs_add_le _ _
      _ = |u.1| * |x.1| + |u.2| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
        exact add_le_add
          (mul_le_mul hu1 hax1 (abs_nonneg _) zero_le_one)
          (mul_le_mul hu2 hax2 (abs_nonneg _) zero_le_one)
      _ = 2 := by ring
  refine ⟨?_, suppFun_le hne fun x hx => le_trans (le_abs_self _) (hbound x hx)⟩
  rcases hne with ⟨x0, hx0⟩
  have h1 : -2 ≤ dot2 u x0 := (abs_le.mp (hbound x0 hx0)).1
  exact le_trans h1 (le_suppFun hK.compact hx0 u)

private lemma suppFun_lipschitz_two_of_box {K : Set Pt} (hK : Body K)
    (hBox : K ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (u v : Pt) :
    |suppFun K u - suppFun K v| ≤ 2 * dist u v := by
  have hne : K.Nonempty := hK.nonempty_int.mono interior_subset
  have hstep : ∀ a b : Pt, suppFun K a - suppFun K b ≤ 2 * dist a b := by
    intro a b
    have hle : suppFun K a ≤ suppFun K b + 2 * dist a b := by
      refine suppFun_le hne fun x hx => ?_
      rcases hBox hx with ⟨hx1, hx2⟩
      have hax1 : |x.1| ≤ 1 := abs_le.mpr hx1
      have hax2 : |x.2| ≤ 1 := abs_le.mpr hx2
      have hd1 : |a.1 - b.1| ≤ dist a b := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using norm_fst_le (a - b)
      have hd2 : |a.2 - b.2| ≤ dist a b := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using norm_snd_le (a - b)
      have hdiff : dot2 a x - dot2 b x = (a.1 - b.1) * x.1 + (a.2 - b.2) * x.2 := by
        unfold dot2; ring
      have hbound : dot2 a x - dot2 b x ≤ 2 * dist a b := by
        calc
          dot2 a x - dot2 b x = (a.1 - b.1) * x.1 + (a.2 - b.2) * x.2 := hdiff
          _ ≤ |(a.1 - b.1) * x.1| + |(a.2 - b.2) * x.2| := by
            exact add_le_add (le_abs_self _) (le_abs_self _)
          _ = |a.1 - b.1| * |x.1| + |a.2 - b.2| * |x.2| := by rw [abs_mul, abs_mul]
          _ ≤ dist a b * 1 + dist a b * 1 := by
            exact add_le_add
              (mul_le_mul hd1 hax1 (abs_nonneg _) dist_nonneg)
              (mul_le_mul hd2 hax2 (abs_nonneg _) dist_nonneg)
          _ = 2 * dist a b := by ring
      linarith [le_suppFun hK.compact hx b]
    linarith
  rw [abs_le]
  refine ⟨?_, hstep u v⟩
  have hrev := hstep v u
  rw [dist_comm] at hrev
  linarith

theorem blaschke_selection_normalized {K : ℕ → Set Pt}
    (hBody : ∀ n, Body (K n))
    (hSimp : ∀ n, stdSimplex2 ⊆ K n)
    (hBox : ∀ n, K n ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    ∃ (Kstar : Set Pt) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Body Kstar ∧
      stdSimplex2 ⊆ Kstar ∧
      Kstar ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      Tendsto (fun n => area (K (φ n))) atTop (𝓝 (area Kstar)) ∧
      Tendsto (fun n => qVal (K (φ n))) atTop (𝓝 (qVal Kstar)) ∧
      Tendsto (fun n => qVal (K (φ n)) / area (K (φ n))) atTop (𝓝 (qVal Kstar / area Kstar)) := by
  have : CompactSpace unitCircle := isCompact_iff_compactSpace.mp isCompact_unitCircle
  let f : ℕ → unitCircle →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u : unitCircle => suppFun (K n) u.1,
        (continuous_suppFun (hBody n).compact).comp continuous_subtype_val⟩
  let A : Set (unitCircle →ᵇ ℝ) := Set.range f
  have hA_in : ∀ (g : unitCircle →ᵇ ℝ) (u : unitCircle), g ∈ A → g u ∈ Set.Icc (-2 : ℝ) 2 := by
    rintro _ u ⟨n, rfl⟩
    exact abs_suppFun_le_two_of_box (hBody n) (hBox n) u.2
  have hA_eq : Equicontinuous ((↑) : A → unitCircle → ℝ) := by
    intro u0
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 3, by positivity, fun u hu g => ?_⟩
    rcases g with ⟨g, n, rfl⟩
    change |suppFun (K n) u0.1 - suppFun (K n) u.1| < ε
    have hLip := suppFun_lipschitz_two_of_box (hBody n) (hBox n) u0.1 u.1
    have hdu : dist u0.1 u.1 < ε / 3 := by rwa [dist_comm]
    linarith
  have hcl_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-2 : ℝ) 2) isCompact_Icc A hA_in hA_eq
  obtain ⟨h, _, φ, hφ_mono, hφ_lim⟩ :=
    hcl_comp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  let Kstar : Set Pt := { x : Pt | ∀ u : unitCircle, dot2 u.1 x ≤ h u }
  have hpt_lim : ∀ u : unitCircle,
      Tendsto (fun n => suppFun (K (φ n)) u.1) atTop (𝓝 (h u)) := by
    intro u
    rw [Metric.tendsto_atTop] at hφ_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hφ_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist u) (hN n hn)
  have hKstar_conv : Convex ℝ Kstar := by
    intro x hx y hy a b ha hb hab u
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
    calc
      a * dot2 u.1 x + b * dot2 u.1 y ≤ a * h u + b * h u := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hx u) ha) (mul_le_mul_of_nonneg_left (hy u) hb)
      _ = h u := by linear_combination h u * hab
  have hKstar_closed : IsClosed Kstar := by
    have hEq : Kstar = ⋂ u : unitCircle, { x : Pt | dot2 u.1 x ≤ h u } := by
      ext x; simp [Kstar]
    rw [hEq]
    exact isClosed_iInter fun u => isClosed_le (continuous_dot2_right u.1) continuous_const
  have hKstar_simp : stdSimplex2 ⊆ Kstar := by
    intro x hx u
    refine ge_of_tendsto' (hpt_lim u) fun n => ?_
    exact le_suppFun (hBody (φ n)).compact (hSimp (φ n) hx) u.1
  have hKstar_box : Kstar ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    have hu1 : ((1 : ℝ), (0 : ℝ)) ∈ unitCircle := by simp [unitCircle, dot2]
    have hu2 : ((-1 : ℝ), (0 : ℝ)) ∈ unitCircle := by simp [unitCircle, dot2]
    have hu3 : ((0 : ℝ), (1 : ℝ)) ∈ unitCircle := by simp [unitCircle, dot2]
    have hu4 : ((0 : ℝ), (-1 : ℝ)) ∈ unitCircle := by simp [unitCircle, dot2]
    have hle1 : h ⟨(1, 0), hu1⟩ ≤ 1 := by
      refine le_of_tendsto' (hpt_lim ⟨(1, 0), hu1⟩) fun n => ?_
      refine suppFun_le ((hBody (φ n)).nonempty_int.mono interior_subset) fun y hy => ?_
      simpa [dot2] using (hBox (φ n) hy).1.2
    have hle2 : h ⟨(-1, 0), hu2⟩ ≤ 1 := by
      refine le_of_tendsto' (hpt_lim ⟨(-1, 0), hu2⟩) fun n => ?_
      refine suppFun_le ((hBody (φ n)).nonempty_int.mono interior_subset) fun y hy => ?_
      have := (hBox (φ n) hy).1.1
      simp only [dot2]; linarith
    have hle3 : h ⟨(0, 1), hu3⟩ ≤ 1 := by
      refine le_of_tendsto' (hpt_lim ⟨(0, 1), hu3⟩) fun n => ?_
      refine suppFun_le ((hBody (φ n)).nonempty_int.mono interior_subset) fun y hy => ?_
      simpa [dot2] using (hBox (φ n) hy).2.2
    have hle4 : h ⟨(0, -1), hu4⟩ ≤ 1 := by
      refine le_of_tendsto' (hpt_lim ⟨(0, -1), hu4⟩) fun n => ?_
      refine suppFun_le ((hBody (φ n)).nonempty_int.mono interior_subset) fun y hy => ?_
      have := (hBox (φ n) hy).2.1
      simp only [dot2]; linarith
    have hx1 : x.1 ≤ 1 := by simpa [dot2] using le_trans (hx ⟨(1, 0), hu1⟩) hle1
    have hx2 : -x.1 ≤ 1 := by simpa [dot2] using le_trans (hx ⟨(-1, 0), hu2⟩) hle2
    have hx3 : x.2 ≤ 1 := by simpa [dot2] using le_trans (hx ⟨(0, 1), hu3⟩) hle3
    have hx4 : -x.2 ≤ 1 := by simpa [dot2] using le_trans (hx ⟨(0, -1), hu4⟩) hle4
    exact ⟨⟨by linarith, hx1⟩, ⟨by linarith, hx3⟩⟩
  have hKstar_body : Body Kstar :=
    { convex := hKstar_conv
      compact := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKstar_closed hKstar_box
      nonempty_int := body_stdSimplex2.nonempty_int.mono (interior_mono hKstar_simp) }
  let o0 : Pt := ((1 / 4 : ℝ), (1 / 4 : ℝ))
  let ρ0 : ℝ := 1 / 8
  have hρ0 : 0 < ρ0 := by norm_num
  let K0 : ℕ → Set Pt := fun n => (fun x : Pt => (-o0) + x) '' K (φ n)
  let Kstar0 : Set Pt := (fun x : Pt => (-o0) + x) '' Kstar
  have hKstar0_comp : IsCompact Kstar0 :=
    hKstar_body.compact.image (continuous_const.add continuous_id)
  have hK0_ball : ∀ n, Metric.closedBall (0 : Pt) ρ0 ⊆ K0 n := by
    intro n x hx
    refine ⟨o0 + x, hSimp (φ n) (closedBall_subset_stdSimplex2 ?_), by simp⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, o0, ρ0] using hx
  let δ : ℕ → ℝ := fun n => dist (f (φ n)) h
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hδ_lt : ∀ᶠ n in atTop, δ n < ρ0 := hδ_lim.eventually (gt_mem_nhds hρ0)
  have hsand : ∀ᶠ n in atTop,
      (1 - δ n / ρ0) • K0 n ⊆ Kstar0 ∧ Kstar0 ⊆ (1 + δ n / ρ0) • K0 n := by
    filter_upwards [hδ_lt] with n hn
    have hδ_nn : 0 ≤ δ n := dist_nonneg
    have hc1_pos : 0 < 1 - δ n / ρ0 := by
      have : δ n / ρ0 < 1 := (div_lt_one hρ0).mpr hn
      linarith
    have hc2_pos : 0 < 1 + δ n / ρ0 := by
      have : 0 ≤ δ n / ρ0 := div_nonneg hδ_nn (le_of_lt hρ0)
      linarith
    have hK0_comp : IsCompact (K0 n) :=
      (hBody (φ n)).compact.image (continuous_const.add continuous_id)
    have hlb : ∀ u : unitCircle, ρ0 ≤ suppFun (K (φ n)) u.1 - dot2 u.1 o0 := by
      intro u
      have h1 := le_suppFun_of_closedBall_subset hK0_comp (le_of_lt hρ0) (hK0_ball n) u.2
      have h2 := suppFun_translate (hBody (φ n)).compact
        ((hBody (φ n)).nonempty_int.mono interior_subset) (-o0) u.1
      have hneg : dot2 u.1 (-o0) = -dot2 u.1 o0 := by
        simpa using dot2_smul_right (-1 : ℝ) u.1 o0
      linarith
    have hdiff : ∀ u : unitCircle, |suppFun (K (φ n)) u.1 - h u| ≤ δ n := fun u =>
      BoundedContinuousFunction.dist_coe_le_dist u
    constructor
    · rintro _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
      refine ⟨o0 + (1 - δ n / ρ0) • ((-o0) + y), ?_, by simp⟩
      intro u
      have hdy : dot2 u.1 y ≤ suppFun (K (φ n)) u.1 := le_suppFun (hBody (φ n)).compact hyK u.1
      have hdu : dot2 u.1 (o0 + (1 - δ n / ρ0) • ((-o0) + y)) =
          dot2 u.1 o0 + (1 - δ n / ρ0) * (dot2 u.1 y - dot2 u.1 o0) := by
        unfold dot2; simp; ring
      rw [hdu]
      have h1 : dot2 u.1 o0 + (1 - δ n / ρ0) * (dot2 u.1 y - dot2 u.1 o0) ≤
          dot2 u.1 o0 + (1 - δ n / ρ0) * (suppFun (K (φ n)) u.1 - dot2 u.1 o0) := by
        nlinarith
      have h2 : (δ n / ρ0) * ρ0 ≤ (δ n / ρ0) * (suppFun (K (φ n)) u.1 - dot2 u.1 o0) :=
        mul_le_mul_of_nonneg_left (hlb u) (div_nonneg hδ_nn (le_of_lt hρ0))
      have h3 : (δ n / ρ0) * ρ0 = δ n := div_mul_cancel₀ _ (ne_of_gt hρ0)
      have h4 := (abs_le.mp (hdiff u)).2
      linarith
    · rintro _ ⟨x, hxKstar, rfl⟩
      let y : Pt := o0 + (1 + δ n / ρ0)⁻¹ • ((-o0) + x)
      have hyK : y ∈ K (φ n) := by
        rw [mem_iff_forall_unitVec_dot2_le_suppFun (hBody (φ n)).convex (hBody (φ n)).compact
          ((hBody (φ n)).nonempty_int.mono interior_subset)]
        intro a
        let u : unitCircle := ⟨unitVec a, unitVec_dot_self a⟩
        have hxu : dot2 u.1 x ≤ h u := hxKstar u
        have hhd : h u ≤ suppFun (K (φ n)) u.1 + δ n := by
          have := (abs_le.mp (hdiff u)).1
          linarith
        have hscale : δ n ≤ (δ n / ρ0) * (suppFun (K (φ n)) u.1 - dot2 u.1 o0) := by
          calc
            δ n = (δ n / ρ0) * ρ0 := (div_mul_cancel₀ _ (ne_of_gt hρ0)).symm
            _ ≤ (δ n / ρ0) * (suppFun (K (φ n)) u.1 - dot2 u.1 o0) :=
              mul_le_mul_of_nonneg_left (hlb u) (div_nonneg hδ_nn (le_of_lt hρ0))
        have hdiff_x : dot2 u.1 x - dot2 u.1 o0 ≤
            (1 + δ n / ρ0) * (suppFun (K (φ n)) u.1 - dot2 u.1 o0) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff_x (inv_nonneg.mpr (le_of_lt hc2_pos))
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc2_pos), one_mul] at hmul
        have hdy : dot2 (unitVec a) y =
            dot2 u.1 o0 + (1 + δ n / ρ0)⁻¹ * (dot2 u.1 x - dot2 u.1 o0) := by
          unfold dot2 y u; simp; ring
        rw [hdy]
        linarith
      refine ⟨(-o0) + y, ⟨y, hyK, rfl⟩, ?_⟩
      simp only [y, neg_add_cancel_left, smul_smul, mul_inv_cancel₀ (ne_of_gt hc2_pos), one_smul]
  have hc1_lim : Tendsto (fun n => (1 - δ n / ρ0) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - δ n / ρ0) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hδ_lim.div_const ρ0)
    simpa using h1.pow 2
  have hc2_lim : Tendsto (fun n => (1 + δ n / ρ0) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 + δ n / ρ0) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hδ_lim.div_const ρ0)
    simpa using h1.pow 2
  have harea_lim : Tendsto (fun n => area (K (φ n))) atTop (𝓝 (area Kstar)) := by
    have hlo : ∀ᶠ n in atTop, area Kstar / (1 + δ n / ρ0) ^ 2 ≤ area (K (φ n)) := by
      filter_upwards [hsand, hδ_lt] with n hsn _
      have hc2_pos : 0 < 1 + δ n / ρ0 := by
        have : 0 ≤ δ n / ρ0 := div_nonneg dist_nonneg (le_of_lt hρ0)
        linarith
      have hK0_comp : IsCompact (K0 n) :=
        (hBody (φ n)).compact.image (continuous_const.add continuous_id)
      have h1 : area Kstar0 ≤ area ((1 + δ n / ρ0) • K0 n) :=
        area_mono_of_isCompact hsn.2 (isCompact_smul_set hK0_comp)
      rw [area_translate, area_smul_set, area_translate] at h1
      exact (div_le_iff₀' (pow_pos hc2_pos 2)).mpr h1
    have hhi : ∀ᶠ n in atTop, area (K (φ n)) ≤ area Kstar / (1 - δ n / ρ0) ^ 2 := by
      filter_upwards [hsand, hδ_lt] with n hsn hn
      have hc1_pos : 0 < 1 - δ n / ρ0 := by
        have : δ n / ρ0 < 1 := (div_lt_one hρ0).mpr hn
        linarith
      have h1 : area ((1 - δ n / ρ0) • K0 n) ≤ area Kstar0 :=
        area_mono_of_isCompact hsn.1 hKstar0_comp
      rw [area_smul_set, area_translate, area_translate] at h1
      exact (le_div_iff₀' (pow_pos hc1_pos 2)).mpr h1
    have hlo_lim : Tendsto (fun n => area Kstar / (1 + δ n / ρ0) ^ 2) atTop (𝓝 (area Kstar)) := by
      have h1 : Tendsto (fun n => area Kstar / (1 + δ n / ρ0) ^ 2) atTop (𝓝 (area Kstar / 1)) :=
        tendsto_const_nhds.div hc2_lim one_ne_zero
      rwa [div_one] at h1
    have hhi_lim : Tendsto (fun n => area Kstar / (1 - δ n / ρ0) ^ 2) atTop (𝓝 (area Kstar)) := by
      have h1 : Tendsto (fun n => area Kstar / (1 - δ n / ρ0) ^ 2) atTop (𝓝 (area Kstar / 1)) :=
        tendsto_const_nhds.div hc1_lim one_ne_zero
      rwa [div_one] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo hhi
  have hqVal_lim : Tendsto (fun n => qVal (K (φ n))) atTop (𝓝 (qVal Kstar)) := by
    have hlo : ∀ᶠ n in atTop, qVal Kstar / (1 + δ n / ρ0) ^ 2 ≤ qVal (K (φ n)) := by
      filter_upwards [hsand, hδ_lt] with n hsn _
      have hc2_pos : 0 < 1 + δ n / ρ0 := by
        have : 0 ≤ δ n / ρ0 := div_nonneg dist_nonneg (le_of_lt hρ0)
        linarith
      have hK0_comp : IsCompact (K0 n) :=
        (hBody (φ n)).compact.image (continuous_const.add continuous_id)
      have h1 : qVal Kstar0 ≤ qVal ((1 + δ n / ρ0) • K0 n) :=
        qVal_mono_of_isCompact hsn.2 (isCompact_smul_set hK0_comp)
      rw [qVal_translate, qVal_smul (ne_of_gt hc2_pos), qVal_translate] at h1
      exact (div_le_iff₀' (pow_pos hc2_pos 2)).mpr h1
    have hhi : ∀ᶠ n in atTop, qVal (K (φ n)) ≤ qVal Kstar / (1 - δ n / ρ0) ^ 2 := by
      filter_upwards [hsand, hδ_lt] with n hsn hn
      have hc1_pos : 0 < 1 - δ n / ρ0 := by
        have : δ n / ρ0 < 1 := (div_lt_one hρ0).mpr hn
        linarith
      have h1 : qVal ((1 - δ n / ρ0) • K0 n) ≤ qVal Kstar0 :=
        qVal_mono_of_isCompact hsn.1 hKstar0_comp
      rw [qVal_smul (ne_of_gt hc1_pos), qVal_translate, qVal_translate] at h1
      exact (le_div_iff₀' (pow_pos hc1_pos 2)).mpr h1
    have hlo_lim : Tendsto (fun n => qVal Kstar / (1 + δ n / ρ0) ^ 2) atTop (𝓝 (qVal Kstar)) := by
      have h1 : Tendsto (fun n => qVal Kstar / (1 + δ n / ρ0) ^ 2) atTop (𝓝 (qVal Kstar / 1)) :=
        tendsto_const_nhds.div hc2_lim one_ne_zero
      rwa [div_one] at h1
    have hhi_lim : Tendsto (fun n => qVal Kstar / (1 - δ n / ρ0) ^ 2) atTop (𝓝 (qVal Kstar)) := by
      have h1 : Tendsto (fun n => qVal Kstar / (1 - δ n / ρ0) ^ 2) atTop (𝓝 (qVal Kstar / 1)) :=
        tendsto_const_nhds.div hc1_lim one_ne_zero
      rwa [div_one] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo hhi
  have hratio_lim :
      Tendsto (fun n => qVal (K (φ n)) / area (K (φ n))) atTop (𝓝 (qVal Kstar / area Kstar)) :=
    hqVal_lim.div harea_lim (ne_of_gt (area_pos_of_body hKstar_body))
  exact ⟨Kstar, φ, hφ_mono, hKstar_body, hKstar_simp, hKstar_box, harea_lim, hqVal_lim, hratio_lim⟩

/-! ### 5. Existence of Global and Normalized Maximizers -/

theorem exists_global_maximizer :
    ∃ K : Set Pt, Body K ∧ ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K := by
  let S : Set ℝ := { r : ℝ | ∃ K : Set Pt, Body K ∧ r = qVal K / area K }
  have hS_ne : S.Nonempty := ⟨qVal stdSimplex2 / area stdSimplex2, stdSimplex2, body_stdSimplex2, rfl⟩
  have hS_bdd : BddAbove S := qVal_div_area_bddAbove
  let R : ℝ := sSup S
  have hstep : ∀ n : ℕ, ∃ K : Set Pt, Body K ∧ stdSimplex2 ⊆ K ∧
      K ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      R - 1 / ((n : ℝ) + 1) < qVal K / area K := by
    intro n
    have hlt : R - 1 / ((n : ℝ) + 1) < R := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨L, hL, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    obtain ⟨M, b, _, hL', hSimp, hBox, hratio⟩ := exists_triangle_normalized hL
    refine ⟨affMap M b '' L, hL', hSimp, ?_, by rwa [hratio]⟩
    intro p hp
    rcases hBox hp with ⟨h1, h2, _⟩
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  choose K hBody hSimp hBox hgt using hstep
  obtain ⟨Kstar, φ, hφ_mono, hKstar_body, _, _, _, _, hratio_lim⟩ :=
    blaschke_selection_normalized hBody hSimp hBox
  have hlo_lim : Tendsto (fun n : ℕ => R - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 R) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub (hinv.comp hφ_mono.tendsto_atTop)
  have hR_lim : Tendsto (fun n => qVal (K (φ n)) / area (K (φ n))) atTop (𝓝 R) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun n => le_of_lt (hgt (φ n)))
      (fun n => le_csSup hS_bdd ⟨K (φ n), hBody (φ n), rfl⟩)
  have hEq : qVal Kstar / area Kstar = R := tendsto_nhds_unique hratio_lim hR_lim
  refine ⟨Kstar, hKstar_body, fun L hL => ?_⟩
  rw [hEq]
  exact le_csSup hS_bdd ⟨L, hL, rfl⟩

theorem exists_normalized_maximizer_of_gt :
    (∃ K0 : Set Pt, Body K0 ∧ kappa * area K0 < qVal K0) →
    ∃ K : Set Pt, Body K ∧ qVal K = 4 ∧ kappa * area K < qVal K ∧ area K < qVal K ∧
      ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K := by
  rintro ⟨K0, hK0, hgt0⟩
  obtain ⟨K, hK, hmax⟩ := exists_global_maximizer
  have hA0 : 0 < area K0 := area_pos_of_body hK0
  have hA : 0 < area K := area_pos_of_body hK
  have hqK_gt : kappa * area K < qVal K := by
    have h1 : kappa < qVal K0 / area K0 := (lt_div_iff₀ hA0).mpr hgt0
    have h2 : kappa < qVal K / area K := lt_of_lt_of_le h1 (hmax K0 hK0)
    exact (lt_div_iff₀ hA).mp h2
  have hqK_pos : 0 < qVal K := qVal_pos_of_body hK
  let c : ℝ := Real.sqrt (4 / qVal K)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hqK_pos)
  have hc_sq : c ^ 2 = 4 / qVal K := Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hqK_pos))
  let K' : Set Pt := c • K
  have hK' : Body K' := hK.smul (ne_of_gt hc_pos)
  have hqK' : qVal K' = 4 := by
    rw [qVal_smul (ne_of_gt hc_pos), hc_sq, div_mul_cancel₀ _ (ne_of_gt hqK_pos)]
  have hratio : qVal K' / area K' = qVal K / area K := by
    rw [qVal_smul (ne_of_gt hc_pos), area_smul_set,
      mul_div_mul_left _ _ (pow_ne_zero 2 (ne_of_gt hc_pos))]
  have hkappa_lt : kappa * area K' < qVal K' := by
    rw [qVal_smul (ne_of_gt hc_pos), area_smul_set]
    have h1 : kappa * (c ^ 2 * area K) = c ^ 2 * (kappa * area K) := by ring
    rw [h1]
    exact mul_lt_mul_of_pos_left hqK_gt (pow_pos hc_pos 2)
  have harea_lt : area K' < qVal K' := by
    have hA' : 0 < area K' := area_pos_of_body hK'
    have h1 : area K' < kappa * area K' := by nlinarith [kappa_gt_one]
    linarith
  refine ⟨K', hK', hqK', hkappa_lt, harea_lt, fun L hL => ?_⟩
  rw [hratio]
  exact hmax L hL

end KuperbergArea
