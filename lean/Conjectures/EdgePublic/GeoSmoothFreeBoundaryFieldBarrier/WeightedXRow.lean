import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc

open MeasureTheory Filter Topology

namespace GeoFreeBdy.WeightedX

/-! ### Global smooth boundary defining function `ρ_Ω` -/

lemma frontier_nonempty_of_smoothDom {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    (frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl : IsClosed Ω := by
    rw [← closure_eq_iff_isClosed]
    ext z; constructor
    · intro hz
      by_cases hm : z ∈ Ω
      · exact hm
      · exact absurd (show z ∈ frontier Ω from ⟨hz, by rwa [hΩ.1.interior_eq]⟩) (by simp [hempty])
    · exact fun hz => subset_closure hz
  have hclopen : IsClopen Ω := ⟨hcl, hΩ.1⟩
  have hne : Ω.Nonempty := hΩ.2.1.nonempty
  have huniv : Ω = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
  have hbd := hΩ.2.2.1.isBounded
  rw [huniv, closure_univ] at hbd
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
  have := Metric.mem_closedBall.mp (hR (Set.mem_univ ((max R 0 + 1 : ℝ) : ℂ)))
  simp only [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R 0] : 0 ≤ max R 0 + 1)] at this
  linarith [le_max_left R 0]

lemma exists_infDist_tube {K U : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, Metric.infDist z K < δ → z ∈ U := by
  have heach : ∀ z ∈ K, ∃ e : ℝ, 0 < e ∧ Metric.ball z e ⊆ U := fun z hz =>
    Metric.isOpen_iff.mp hU z (hKU hz)
  choose e he_pos he_sub using fun (z : K) => heach z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball z.1 (e z / 2))
    (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [he_pos ⟨z, hz⟩])⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hz⟩ := hKne
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact ⟨w, hw⟩
  let δ : ℝ := t.inf' ht_ne (fun w => e w / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun w _ => by linarith [he_pos w]
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hKne).mp hz
  obtain ⟨w, hwt, hyw⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hδ_le : δ ≤ e w / 2 := Finset.inf'_le _ hwt
  exact he_sub w (by
    rw [Metric.mem_ball]
    calc dist z w.1 ≤ dist z y + dist y w.1 := dist_triangle _ _ _
      _ < δ + e w / 2 := add_lt_add hdist (Metric.mem_ball.mp hyw)
      _ ≤ e w := by linarith)

private lemma bdf_neg_fderiv_nn {Ω : Set ℂ} {g : ℂ → ℝ} {r : ℝ} {w z ν₀ : ℂ}
    (hg_cd : ContDiff ℝ smTop g) (hzb : z ∈ Metric.ball w r) (hgz : g z = 0)
    (hiff : ∀ u ∈ Metric.ball w r, u ∈ Ω ↔ g u < 0)
    (hev_Ω : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) * ν₀ ∈ Ω) :
    0 ≤ -fderiv ℝ g z ν₀ := by
  have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ) * ν₀) ν₀ 0 := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ν₀
    simpa using h0.const_add z
  have hdf : HasFDerivAt g (fderiv ℝ g z) (z + ((0 : ℝ) : ℂ) * ν₀) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact (hg_cd.differentiable smTop_ne_zero z).hasFDerivAt
  have hdw : HasDerivAt (fun t : ℝ => -g (z + (t : ℂ) * ν₀)) (-fderiv ℝ g z ν₀) 0 :=
    (hdf.comp_hasDerivAt 0 hlin).neg
  have hslope : Tendsto (fun t : ℝ => (-g (z + (t : ℂ) * ν₀)) / t) (𝓝[>] 0)
      (𝓝 (-fderiv ℝ g z ν₀)) :=
    hdw.tendsto_slope_zero_right.congr fun t => by
      rw [zero_add, Complex.ofReal_zero, zero_mul, add_zero, hgz, neg_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hball : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) * ν₀ ∈ Metric.ball w r := by
    have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ) * ν₀) 0 :=
      (continuous_const.add (Complex.continuous_ofReal.mul (continuous_const (y := ν₀)))).continuousAt
    have hm : Metric.ball w r ∈ 𝓝 (z + ((0 : ℝ) : ℂ) * ν₀) := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]; exact Metric.isOpen_ball.mem_nhds hzb
    exact nhdsWithin_le_nhds (hc.eventually hm)
  refine ge_of_tendsto hslope ?_
  filter_upwards [hev_Ω, hball, self_mem_nhdsWithin] with t htΩ htb htpos
  exact div_nonneg (by linarith [(hiff _ htb).mp htΩ]) htpos.le

lemma exists_global_bdf {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ (ρ : ℂ → ℝ) (δ₀ : ℝ), 0 < δ₀ ∧
      ContDiff ℝ smTop ρ ∧
      (∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0)) ∧
      (∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z)) := by
  classical
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_smoothDom hΩ
  have hfr_cpct : IsCompact (frontier Ω) :=
    hΩ.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hraw : ∀ w ∈ frontier Ω, ∃ (g : ℂ → ℝ) (rw : ℝ), 0 < rw ∧ ContDiff ℝ smTop g ∧
      g w = 0 ∧ (∀ z ∈ Metric.ball w rw, dx g z ≠ 0 ∨ dy g z ≠ 0) ∧
      (∀ z ∈ Metric.ball w rw, z ∈ Ω ↔ g z < 0) := fun w hw => by
    obtain ⟨g, rg, hrg, hgc, hgz, hgg, hgi⟩ := hΩ.2.2.2 w hw
    have hopen : IsOpen {z : ℂ | dx g z ≠ 0 ∨ dy g z ≠ 0} :=
      (isOpen_ne_fun (contDiff_dx hgc).continuous continuous_const).union
        (isOpen_ne_fun (contDiff_dy hgc).continuous continuous_const)
    obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.mp hopen w hgg
    refine ⟨g, min rg e, lt_min hrg he, hgc, hgz,
      fun z hz => heb (Metric.ball_subset_ball (min_le_right _ _) hz),
      fun z hz => hgi z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
  choose f r hr hfc hfz hfg hiff using fun (w : frontier Ω) => hraw w.1 w.2
  have hcov : frontier Ω ⊆ ⋃ w : frontier Ω, Metric.ball w.1 (r w / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [hr ⟨z, hz⟩])⟩
  obtain ⟨s, hs⟩ := hfr_cpct.elim_finite_subcover (fun w : frontier Ω => Metric.ball w.1 (r w / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let ψ : frontier Ω → ContDiffBump (0 : ℂ) := fun w => ⟨r w / 2, 3 * r w / 4, by linarith [hr w], by linarith [hr w]⟩
  let ρ : ℂ → ℝ := fun z => ∑ w ∈ s, ψ w (z - w.1) * (-f w z)
  have hρ_cd : ContDiff ℝ smTop ρ := by
    refine ContDiff.sum fun w _ => ?_
    have hψc : ContDiff ℝ smTop (fun z : ℂ => ψ w (z - w.1)) :=
      ((ψ w).contDiff (n := (⊤ : ℕ∞)) |>.of_le (by exact le_rfl)).comp (contDiff_id.sub contDiff_const)
    exact hψc.mul (hfc w).neg
  have hf_zero_fr : ∀ (w : frontier Ω) (z : ℂ), z ∈ frontier Ω → z ∈ Metric.ball w.1 (r w) → f w z = 0 := by
    intro w z hz hzb
    have hnot : z ∉ Ω := fun hm => by
      have : z ∈ interior Ω := hΩ.1.interior_eq.symm ▸ hm
      exact hz.2 this
    have hge : 0 ≤ f w z := by
      by_contra hlt; push Not at hlt; exact hnot ((hiff w z hzb).mpr hlt)
    have hle : f w z ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hopen : IsOpen (Metric.ball w.1 (r w) ∩ (f w) ⁻¹' Set.Ioi 0) :=
        Metric.isOpen_ball.inter (isOpen_Ioi.preimage (hfc w).continuous)
      have hmem : z ∈ Metric.ball w.1 (r w) ∩ (f w) ⁻¹' Set.Ioi 0 := ⟨hzb, hgt⟩
      obtain ⟨y, hyin, hyΩ⟩ := mem_closure_iff.mp hz.1 _ hopen hmem
      have : f w y < 0 := (hiff w y hyin.1).mp hyΩ
      linarith [show 0 < f w y from hyin.2]
    linarith
  have hfr_prop : ∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0) := by
    intro z hz
    have hρ0 : ρ z = 0 := Finset.sum_eq_zero fun w _ => by
      by_cases hzb : z ∈ Metric.ball w.1 (r w)
      · rw [hf_zero_fr w z hz hzb, neg_zero, mul_zero]
      · have hdist : (ψ w).rOut ≤ dist (z - w.1) 0 := by
          rw [dist_zero_right, ← dist_eq_norm]
          have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
          change 3 * r w / 4 ≤ _; linarith [hr w]
        rw [(ψ w).zero_of_le_dist hdist, zero_mul]
    obtain ⟨w₀, hw₀_s, hw₀_b⟩ := Set.mem_iUnion₂.mp (hs hz)
    let ν₀ : ℂ := ((-dx (f w₀) z : ℝ) : ℂ) + ((-dy (f w₀) z : ℝ) : ℂ) * Complex.I
    have hν₀_pos : 0 < dx (f w₀) z ^ 2 + dy (f w₀) z ^ 2 := by
      rcases hfg w₀ z (Metric.ball_subset_ball (by linarith [hr w₀]) hw₀_b) with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (dy (f w₀) z)]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (dx (f w₀) z)]
    have hvec : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ (v : ℂ),
        fderiv ℝ g z v = v.re * dx g z + v.im * dy g z := fun {g} hg v => by
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hg.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hg.differentiable smTop_ne_zero z)]
    have hdir_pos : 0 < fderiv ℝ ρ z ν₀ := by
      -- First show `f_{w₀}` is strictly negative along `z + t ν₀` for small `t > 0`
      have hfz0 : f w₀ z = 0 := hf_zero_fr w₀ z hz (Metric.ball_subset_ball (by linarith [hr w₀]) hw₀_b)
      have hdw0 : HasDerivAt (fun t : ℝ => f w₀ (z + (t : ℂ) * ν₀)) (-(dx (f w₀) z ^ 2 + dy (f w₀) z ^ 2)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ) * ν₀) ν₀ 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ν₀).const_add z
        have hdf : HasFDerivAt (f w₀) (fderiv ℝ (f w₀) z) (z + ((0 : ℝ) : ℂ) * ν₀) := by
          simpa using ((hfc w₀).differentiable smTop_ne_zero z).hasFDerivAt
        refine (hdf.comp_hasDerivAt 0 hlin).congr_deriv ?_
        rw [hvec (hfc w₀) ν₀]; simp [ν₀]; ring
      have hslope0 : Tendsto (fun t : ℝ => f w₀ (z + (t : ℂ) * ν₀) / t) (𝓝[>] 0)
          (𝓝 (-(dx (f w₀) z ^ 2 + dy (f w₀) z ^ 2))) := by
        have h := hdw0.tendsto_slope_zero_right
        simpa [hfz0, smul_eq_mul, div_eq_inv_mul] using h
      have hev_Ω : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) * ν₀ ∈ Ω := by
        have h1 := hslope0.eventually (Iio_mem_nhds (by linarith : -(dx (f w₀) z ^ 2 + dy (f w₀) z ^ 2) < 0))
        have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) * ν₀ ∈ Metric.ball w₀.1 (r w₀) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt.eventually
            (Metric.isOpen_ball.mem_nhds (by simpa using Metric.ball_subset_ball (by linarith [hr w₀]) hw₀_b))
        filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 htpos
        exact (hiff w₀ _ ht2).mpr (by
          have : f w₀ (z + (t : ℂ) * ν₀) < 0 := by
            have := (div_lt_iff₀ htpos).mp ht1; linarith
          exact this)
      -- Now evaluate `fderiv ℝ ρ z ν₀ = ∑ w ∈ s, ψ w (z - w.1) * (-fderiv ℝ (f w) z ν₀)`
      have hterm_deriv : ∀ w ∈ s, fderiv ℝ (fun u => ψ w (u - w.1) * (-f w u)) z ν₀ =
          ψ w (z - w.1) * (-fderiv ℝ (f w) z ν₀) := fun w _ => by
        by_cases hzb : z ∈ Metric.ball w.1 (r w)
        · have hfz_w : f w z = 0 := hf_zero_fr w z hz hzb
          have hd1 : DifferentiableAt ℝ (fun u : ℂ => ψ w (u - w.1)) z :=
            (((ψ w).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).comp z
              (differentiableAt_id.sub (differentiableAt_const _))
          have hd2 : DifferentiableAt ℝ (fun u : ℂ => -f w u) z :=
            ((hfc w).differentiable smTop_ne_zero z).neg
          change fderiv ℝ ((fun u => ψ w (u - w.1)) * (fun u => -f w u)) z ν₀ = _
          rw [(hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv]
          simp [hfz_w, smul_apply]
        · have hev0 : (fun u : ℂ => ψ w (u - w.1) * (-f w u)) =ᶠ[𝓝 z] 0 := by
            have hopen : IsOpen {u : ℂ | 3 * r w / 4 < dist u w.1} :=
              isOpen_lt continuous_const (continuous_id.dist continuous_const)
            have hz_in : 3 * r w / 4 < dist z w.1 := by
              have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
              linarith [hr w]
            filter_upwards [hopen.mem_nhds hz_in] with u hu
            have h0 : ψ w (u - w.1) = 0 := (ψ w).zero_of_le_dist (by
              rw [dist_zero_right, ← dist_eq_norm]; exact le_of_lt hu)
            simp [h0]
          have h0 : ψ w (z - w.1) = 0 := (ψ w).zero_of_le_dist (by
            rw [dist_zero_right, ← dist_eq_norm]
            have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
            change 3 * r w / 4 ≤ _; linarith [hr w])
          rw [hev0.fderiv_eq, h0]; simp
      have hterm_nn : ∀ w ∈ s, 0 ≤ ψ w (z - w.1) * (-fderiv ℝ (f w) z ν₀) := fun w _ => by
        by_cases hzb : z ∈ Metric.ball w.1 (r w)
        · exact mul_nonneg (ψ w).nonneg
            (bdf_neg_fderiv_nn (hfc w) hzb (hf_zero_fr w z hz hzb) (hiff w) hev_Ω)
        · have h0 : ψ w (z - w.1) = 0 := (ψ w).zero_of_le_dist (by
            rw [dist_zero_right, ← dist_eq_norm]
            have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
            change 3 * r w / 4 ≤ _; linarith [hr w])
          rw [h0, zero_mul]
      have hfderiv_sum : fderiv ℝ ρ z ν₀ = ∑ w ∈ s, ψ w (z - w.1) * (-fderiv ℝ (f w) z ν₀) := by
        have hsum : HasFDerivAt ρ (∑ w ∈ s, fderiv ℝ (fun u => ψ w (u - w.1) * (-f w u)) z) z :=
          HasFDerivAt.fun_sum fun w _ =>
            ((((ψ w).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)).mul
              (hfc w).neg).differentiable smTop_ne_zero z |>.hasFDerivAt
        rw [hsum.fderiv, sum_apply]
        exact Finset.sum_congr rfl hterm_deriv
      rw [hfderiv_sum]
      have hterm_w0 : ψ w₀ (z - w₀.1) * (-fderiv ℝ (f w₀) z ν₀) = dx (f w₀) z ^ 2 + dy (f w₀) z ^ 2 := by
        have h1 : ψ w₀ (z - w₀.1) = 1 := (ψ w₀).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact (Metric.mem_ball.mp hw₀_b).le)
        rw [h1, one_mul, hvec (hfc w₀) ν₀]; simp [ν₀]; ring
      exact lt_of_lt_of_le (hterm_w0 ▸ hν₀_pos) (Finset.single_le_sum hterm_nn hw₀_s)
    refine ⟨hρ0, ?_⟩
    by_contra hboth; push Not at hboth
    rw [hvec hρ_cd ν₀, hboth.1, hboth.2] at hdir_pos; simp at hdir_pos
  -- Choose `δ₀ > 0` so `infDist z (frontier Ω) < δ₀` implies `z ∈ ⋃ w ∈ s, ball w (r w / 2)`
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
    exists_infDist_tube hfr_cpct hfr_ne (isOpen_biUnion fun _ _ => Metric.isOpen_ball) hs
  refine ⟨ρ, δ₀, hδ₀, hρ_cd, hfr_prop, fun z hz => ?_⟩
  obtain ⟨w₀, hw₀_s, hw₀_b⟩ := Set.mem_iUnion₂.mp (hδ₀_sub z hz)
  constructor
  · intro hzΩ
    have hnn : ∀ w ∈ s, 0 ≤ ψ w (z - w.1) * (-f w z) := fun w _ => by
      by_cases hzb : z ∈ Metric.ball w.1 (r w)
      · exact mul_nonneg (ψ w).nonneg (by linarith [(hiff w z hzb).mp hzΩ])
      · have h0 : ψ w (z - w.1) = 0 := (ψ w).zero_of_le_dist (by
          rw [dist_zero_right, ← dist_eq_norm]
          have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
          change 3 * r w / 4 ≤ _; linarith [hr w])
        rw [h0, zero_mul]
    have hpos_w0 : 0 < ψ w₀ (z - w₀.1) * (-f w₀ z) := by
      have h1 : ψ w₀ (z - w₀.1) = 1 := (ψ w₀).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hw₀_b).le)
      rw [h1, one_mul]
      linarith [(hiff w₀ z (Metric.ball_subset_ball (by linarith [hr w₀]) hw₀_b)).mp hzΩ]
    exact lt_of_lt_of_le hpos_w0 (Finset.single_le_sum hnn hw₀_s)
  · intro hρ_pos
    by_contra hnot
    have hnp : ∀ w ∈ s, ψ w (z - w.1) * (-f w z) ≤ 0 := fun w _ => by
      by_cases hzb : z ∈ Metric.ball w.1 (r w)
      · have hge : 0 ≤ f w z := by
          by_contra hlt; push Not at hlt; exact hnot ((hiff w z hzb).mpr hlt)
        exact mul_nonpos_of_nonneg_of_nonpos (ψ w).nonneg (by linarith)
      · have h0 : ψ w (z - w.1) = 0 := (ψ w).zero_of_le_dist (by
          rw [dist_zero_right, ← dist_eq_norm]
          have : r w ≤ dist z w.1 := le_of_not_gt (by simpa [Metric.mem_ball] using hzb)
          change 3 * r w / 4 ≤ _; linarith [hr w])
        rw [h0, zero_mul]
    have := Finset.sum_nonpos hnp
    linarith

/-! ### Smooth concave step function `S_0 : ℝ → ℝ` with `S_0(0)=0`, `S_0(≥1)=1`, `S_0' ≥ 0`, `S_0'' ≤ 0` -/

private noncomputable def stepPsi (u : ℝ) : ℝ := 1 - Real.smoothTransition (2 * u - 1)
private noncomputable def stepMass : ℝ := ∫ u in (0 : ℝ)..1, stepPsi u
noncomputable def concaveStep (t : ℝ) : ℝ := (∫ u in (0 : ℝ)..t, stepPsi u) / stepMass

private lemma stepPsi_contDiff : ContDiff ℝ smTop stepPsi :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma stepPsi_bounds (u : ℝ) : 0 ≤ stepPsi u ∧ stepPsi u ≤ 1 := by
  unfold stepPsi
  exact ⟨by linarith [Real.smoothTransition.le_one (2 * u - 1)],
    by linarith [Real.smoothTransition.nonneg (2 * u - 1)]⟩

private lemma stepPsi_one_of_le {u : ℝ} (hu : u ≤ 1 / 2) : stepPsi u = 1 := by
  unfold stepPsi; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma stepPsi_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : stepPsi u = 0 := by
  unfold stepPsi; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma stepMass_ge_half : (1 / 2 : ℝ) ≤ stepMass := by
  unfold stepMass
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) 0 (1 / 2))
    (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) (1 / 2) 1)
  have h2 : ∫ u in (0 : ℝ)..(1 / 2), stepPsi u = 1 / 2 := by
    have : ∫ u in (0 : ℝ)..(1 / 2), stepPsi u = ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
      intervalIntegral.integral_congr fun u hu =>
        stepPsi_one_of_le (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu.2)
    rw [this]; simp
  have h3 : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, stepPsi u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => (stepPsi_bounds u).1
  linarith

private lemma stepMass_pos : 0 < stepMass := by linarith [stepMass_ge_half]

lemma concaveStep_hasDerivAt (t : ℝ) : HasDerivAt concaveStep (stepPsi t / stepMass) t := by
  unfold concaveStep
  exact (intervalIntegral.integral_hasDerivAt_right
    (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) 0 t)
    (stepPsi_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    stepPsi_contDiff.continuous.continuousAt).div_const stepMass

lemma concaveStep_contDiff : ContDiff ℝ smTop concaveStep := by
  rw [show (smTop : WithTop ℕ∞) = smTop + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (concaveStep_hasDerivAt t).differentiableAt, fun h => absurd h WithTop.coe_ne_top, ?_⟩
  have heq : deriv concaveStep = fun t => stepPsi t / stepMass := funext fun t => (concaveStep_hasDerivAt t).deriv
  rw [heq]; exact stepPsi_contDiff.div_const stepMass

lemma concaveStep_zero : concaveStep 0 = 0 := by unfold concaveStep; simp

lemma concaveStep_one_of_ge {t : ℝ} (ht : 1 ≤ t) : concaveStep t = 1 := by
  unfold concaveStep
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) 0 1)
    (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) 1 t)
  have h2 : ∫ u in (1 : ℝ)..t, stepPsi u = 0 := by
    have : ∫ u in (1 : ℝ)..t, stepPsi u = ∫ _ in (1 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu =>
        stepPsi_zero_of_ge (by rw [Set.uIcc_of_le ht] at hu; exact hu.1)
    rw [this]; simp
  rw [← h1, h2, add_zero]; exact div_self stepMass_pos.ne'

lemma concaveStep_bounds_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ concaveStep t ∧ concaveStep t ≤ 1 := by
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg ht fun u _ => (stepPsi_bounds u).1) stepMass_pos.le
  · by_cases h1 : 1 ≤ t
    · rw [concaveStep_one_of_ge h1]
    · have hle : ∫ u in (0 : ℝ)..t, stepPsi u ≤ stepMass := by
        unfold stepMass
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) 0 t)
          (stepPsi_contDiff.continuous.intervalIntegrable (μ := volume) t 1)
        have hnn : 0 ≤ ∫ u in t..1, stepPsi u :=
          intervalIntegral.integral_nonneg (le_of_not_ge h1) fun u _ => (stepPsi_bounds u).1
        linarith
      exact (div_le_one stepMass_pos).mpr hle

lemma concaveStep_deriv_eq (t : ℝ) : deriv concaveStep t = stepPsi t / stepMass :=
  (concaveStep_hasDerivAt t).deriv

lemma concaveStep_deriv_bounds (t : ℝ) :
    0 ≤ deriv concaveStep t ∧ deriv concaveStep t ≤ 1 / stepMass := by
  rw [concaveStep_deriv_eq t]
  exact ⟨div_nonneg (stepPsi_bounds t).1 stepMass_pos.le,
    div_le_div_of_nonneg_right (stepPsi_bounds t).2 stepMass_pos.le⟩

lemma concaveStep_deriv_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : deriv concaveStep t = 0 := by
  rw [concaveStep_deriv_eq t, stepPsi_zero_of_ge ht, zero_div]

lemma concaveStep_deriv2_nonpos (t : ℝ) : deriv (deriv concaveStep) t ≤ 0 := by
  have hanti : Antitone (deriv concaveStep) := fun a b hab => by
    rw [concaveStep_deriv_eq a, concaveStep_deriv_eq b]
    refine div_le_div_of_nonneg_right ?_ stepMass_pos.le
    unfold stepPsi
    linarith [Real.smoothTransition.monotone (show 2 * a - 1 ≤ 2 * b - 1 by linarith)]
  exact hanti.deriv_nonpos

/-! ### Helper: `∫_Ω χ V_i > 0` from `2π ∑ j, L i j ≥ ∫_Ω χ V_i` -/

private lemma chi_mul_comp0_integrable {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (f : HSpace D) : Integrable (fun z => D.χ z * comp0 f z) (volume.restrict Ω) := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
  have habs := (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hΩ.1.measurableSet Set.Subset.rfl f).1
  have hvac : volume.restrict Ω ≪ μχ D :=
    Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
      unfold μχ at hA0
      rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm] at hA0
      have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ Ω) ≤
          ∫⁻ z in A ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hAm.inter hΩ.1.measurableSet) fun z hz =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
      have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hA0) bot_le)).resolve_left
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rwa [Measure.restrict_apply hAm]
  have hf_m : AEStronglyMeasurable (comp0 f) (volume.restrict Ω) :=
    ((Lp.aestronglyMeasurable f).mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))
      |>.comp_quasiMeasurePreserving ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac hvac
  refine (habs.abs.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hf_m) ?_
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (D.hχ_pos z (subset_closure hz))]
  exact mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hMχ z (subset_closure hz)))).trans (le_max_left _ _))
    (abs_nonneg _)

lemma integral_chi_Vvec_pos {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    0 < ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  obtain ⟨k_hi, hk_hi, hk_bd⟩ := exists_k_max hΩ D
  have hvac : volume.restrict Ω ≪ μχ D :=
    Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
      unfold μχ at hA0
      rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm] at hA0
      have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ Ω) ≤
          ∫⁻ z in A ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hAm.inter hΩ.1.measurableSet) fun z hz =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
      have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hA0) bot_le)).resolve_left
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rwa [Measure.restrict_apply hAm]
  have hnn_ae : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ D.χ z * comp0 (Vvec hΩ D i).1 z := by
    filter_upwards [hvac (Vvec_comp0_nonneg hΩ D i), ae_restrict_mem hΩ.1.measurableSet] with z hz1 hz2
    exact mul_nonneg (D.hχ_pos z (subset_closure hz2)).le hz1
  by_contra hle; push Not at hle
  have h0 : ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn_ae)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae (chi_mul_comp0_integrable hΩ D _)).mp h0
  have hV0_ae : ∀ᵐ z ∂volume.restrict Ω, comp0 (Vvec hΩ D i).1 z = 0 := by
    filter_upwards [hae0, ae_restrict_mem hΩ.1.measurableSet] with z hz1 hz2
    exact (mul_eq_zero.mp hz1).resolve_left (D.hχ_pos z (subset_closure hz2)).ne'
  let c₀ := Real.sqrt ((k_hi * D.c_hi ^ 2)⁻¹)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (inv_pos.mpr (mul_pos hk_hi (sq_pos_of_pos (lt_of_lt_of_le D.hc_lo_pos D.hc_le))))
  let ρ : ℝ := min D.r (c₀ / (4 * (‖Vvec hΩ D i‖ + 1)))
  have hρ : 0 < ρ := lt_min D.hr_pos (by positivity)
  have hρ_le : ρ ≤ D.r := min_le_left _ _
  let S := Metric.closedBall (D.zs i) ρ
  have hS_vol : (volume S).toReal = Real.pi * ρ ^ 2 := by
    rw [Complex.volume_closedBall]; simp [hρ.le]; ring
  have hS_pos : 0 < (volume S).toReal := by rw [hS_vol]; positivity
  have hS_Ω : S ⊆ Ω := (Metric.closedBall_subset_closedBall hρ_le).trans (D.hball_sub i)
  have havg0 : ∫ z in S, comp0 (Vvec hΩ D i).1 z = 0 :=
    integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hS_Ω hV0_ae)
  have htr := trace_avg_bound_X hΩ D i hρ hρ_le Metric.isClosed_closedBall.measurableSet
    Set.Subset.rfl hS_pos hk_hi hk_bd (Vvec hΩ D i)
  rw [evalCLM_Vvec, ite_eq_left rfl, havg0, mul_zero, sub_zero, abs_one, hS_vol] at htr
  have hlt : 2 * Real.pi * ρ ^ 3 / (Real.pi * ρ ^ 2 * c₀) * ‖Vvec hΩ D i‖ < 1 := by
    have heq : 2 * Real.pi * ρ ^ 3 / (Real.pi * ρ ^ 2 * c₀) = 2 * ρ / c₀ := by field_simp
    rw [heq]
    have hρ_b : ρ ≤ c₀ / (4 * (‖Vvec hΩ D i‖ + 1)) := min_le_right _ _
    calc 2 * ρ / c₀ * ‖Vvec hΩ D i‖
        ≤ 2 * (c₀ / (4 * (‖Vvec hΩ D i‖ + 1))) / c₀ * ‖Vvec hΩ D i‖ := by gcongr
      _ = ‖Vvec hΩ D i‖ / (2 * (‖Vvec hΩ D i‖ + 1)) := by field_simp; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg (Vvec hΩ D i)]
  linarith

/-! ### Collar `L¹` strip bound `∫_{Ω ∩ {infDist < δ₁, ρ < δ}} |U| ≤ C δ^(3/2) ‖U‖_X` -/

private lemma l1_strip_bound_unit {Ω : Set ℂ} (hΩ : SmoothDom Ω) {ρ U : ℂ → ℝ}
    {r c₀ δ : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδr : δ / c₀ ≤ r / 4)
    (hρ_cd : ContDiff ℝ smTop ρ) (hU_cd : ContDiff ℝ smTop U) (hU_ts : tsupport U ⊆ Ω)
    (hdx_lb : ∀ z : ℂ, |z.re| < r → |z.im| < r → c₀ ≤ dx ρ z)
    (hiff : ∀ z : ℂ, |z.re| < r → |z.im| < r → (z ∈ Ω ↔ 0 < ρ z)) :
    let S : Set ℂ := {z : ℂ | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ z ∈ Ω ∧ ρ z < δ}
    ∫ z in S, |U z| ≤ (δ / c₀) * Real.sqrt (δ / c₀) * Real.sqrt r *
      Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := by
  intro S
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (hΩ.1.inter (isOpen_lt hρ_cd.continuous continuous_const)))).measurableSet
  have hS_sub : S ⊆ Ω := fun _ hz => hz.2.2.1
  have hU_zero_of_not : ∀ z ∉ Ω, U z = 0 := fun z hz => by
    by_contra hne; exact hz (hU_ts (subset_tsupport U hne))
  have hmp : MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  let S' : Set (ℝ × ℝ) := Complex.measurableEquivRealProd '' S
  have hS'_meas : MeasurableSet S' :=
    Complex.measurableEquivRealProd.measurableEmbedding.measurableSet_image.mpr hS_meas
  have hL_eq : ∫ z in S, |U z| = ∫ y in (-r / 2)..(r / 2),
      ∫ x in (-r / 2)..(r / 2), S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y) := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' S' = S :=
      Complex.measurableEquivRealProd.injective.preimage_image S
    have h1 : ∫ z in S, |U z| = ∫ p in S', |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)| := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) S']
      refine setIntegral_congr_fun (hpre.symm ▸ hS_meas) fun z _ => ?_
      dsimp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
      exact congrArg (fun w => |U w|) (Complex.re_add_im z).symm
    rw [h1, ← integral_indicator hS'_meas, Measure.volume_eq_prod ℝ ℝ]
    have hF_int : Integrable (S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      have hU_i : IntegrableOn (fun z => |U z|) Ω :=
        intOn_of_contOn_compact hΩ.2.2.1 hU_cd.continuous.abs.continuousOn
      have hU_S : IntegrableOn (fun z => |U z|) S := hU_i.mono_set hS_sub
      have hcomp : Integrable (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|)
          (Complex.measurableEquivRealProd z)) := by
        have heq : (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|)
            (Complex.measurableEquivRealProd z)) = S.indicator (fun z => |U z|) := by
          ext z; by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem (⟨z, hz, rfl⟩ : _ ∈ S'), Set.indicator_of_mem hz]
            dsimp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
            exact congrArg (fun w => |U w|) (Complex.re_add_im z)
          · have hz' : Complex.measurableEquivRealProd z ∉ S' := fun ⟨w, hw, hwe⟩ =>
              hz (Complex.measurableEquivRealProd.injective hwe ▸ hw)
            rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
        rw [heq]; exact (integrable_indicator_iff hS_meas).mpr hU_S
      exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp hcomp
    rw [integral_prod_symm _ hF_int]
    rw [intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2)]
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioc (-r / 2) (r / 2)
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Ioc (-r / 2) (r / 2)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; change S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y) = 0
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨z, hz, hze⟩
        have hx_eq : z.re = x := by simpa [Complex.measurableEquivRealProd] using congrArg Prod.fst hze
        have hlt := abs_lt.mp (hx_eq ▸ hz.1)
        exact hx ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem hy]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      change S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y) = 0
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨z, hz, hze⟩
      have hy_eq : z.im = y := by simpa [Complex.measurableEquivRealProd] using congrArg Prod.snd hze
      have hlt := abs_lt.mp (hy_eq ▸ hz.2.1)
      exact hy ⟨by linarith, by linarith⟩
  -- Pointwise 1D energy on each horizontal slice `y`
  let Eslice : ℝ → ℝ := fun y => ∫ s in (-r)..r, (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
      dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2)
  have hG_cont : Continuous (fun z : ℂ => dx U z ^ 2 + dy U z ^ 2) :=
    ((contDiff_dx hU_cd).continuous.pow 2).add ((contDiff_dy hU_cd).continuous.pow 2)
  have hEslice_cont : Continuous Eslice := by
    have hcont_u : Continuous (Function.uncurry fun y s : ℝ =>
        dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 + dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) := by
      have hmap : Continuous (fun p : ℝ × ℝ => ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_const (y := Complex.I)))
      exact hG_cont.comp hmap
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont_u (-r) r
  have hEslice_int_le : ∫ y in (-r / 2)..(r / 2), Eslice y ≤ ∫ z in Ω, dx U z ^ 2 + dy U z ^ 2 := by
    let Q' : Set (ℝ × ℝ) := Set.Ioc (-r) r ×ˢ Set.Ioc (-r / 2) (r / 2)
    have hQ'_meas : MeasurableSet Q' := measurableSet_Ioc.prod measurableSet_Ioc
    have hQ'_sub : IntegrableOn (fun p : ℝ × ℝ => dx U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2 +
        dy U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2) Q' (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact ((hG_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const (y := Complex.I))))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h_iter : ∫ y in (-r / 2)..(r / 2), Eslice y =
        ∫ p in Q', (dx U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2 +
          dy U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2)]
      simp_rw [show ∀ y, Eslice y = ∫ s in Set.Ioc (-r) r, (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
          dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) from fun y => intervalIntegral.integral_of_le (by linarith)]
      have hprod_int : Integrable (fun p : ℝ × ℝ => dx U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2 +
          dy U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2)
          ((volume.restrict (Set.Ioc (-r) r)).prod (volume.restrict (Set.Ioc (-r / 2) (r / 2)))) := by
        rw [Measure.prod_restrict]; exact hQ'_sub
      rw [← integral_prod_symm _ hprod_int, Measure.prod_restrict]
      rfl
    rw [h_iter]
    let Q : Set ℂ := Complex.measurableEquivRealProd ⁻¹' Q'
    have hQ_meas : MeasurableSet Q := hQ'_meas.preimage Complex.measurableEquivRealProd.measurable
    have h_to_C : ∫ p in Q', (dx U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2 +
        dy U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2) = ∫ z in Q, dx U z ^ 2 + dy U z ^ 2 := by
      rw [← hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding _ Q']
      refine setIntegral_congr_fun hQ_meas fun z _ => ?_
      dsimp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
      exact congrArg (fun w => dx U w ^ 2 + dy U w ^ 2) (Complex.re_add_im z)
    rw [h_to_C]
    have hzero_out : ∀ z ∉ Ω, dx U z ^ 2 + dy U z ^ 2 = 0 := fun z hz => by
      have hnot : z ∉ tsupport U := fun h => hz (hU_ts h)
      have hev : U =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport U).isOpen_compl.mem_nhds hnot)
          fun w hw => image_eq_zero_of_notMem_tsupport hw
      have hfd : fderiv ℝ U z = 0 := by rw [hev.fderiv_eq]; simp
      have hdx0 : dx U z = 0 := by rw [dx_eq_fderiv (hU_cd.differentiable smTop_ne_zero z), hfd]; simp
      have hdy0 : dy U z = 0 := by rw [dy_eq_fderiv (hU_cd.differentiable smTop_ne_zero z), hfd]; simp
      rw [hdx0, hdy0]; ring
    have hQ_inter : ∫ z in Q, dx U z ^ 2 + dy U z ^ 2 = ∫ z in Q ∩ Ω, dx U z ^ 2 + dy U z ^ 2 := by
      rw [← integral_indicator hQ_meas, ← integral_indicator (hQ_meas.inter hΩ.1.measurableSet)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases h1 : z ∈ Q
      · by_cases h2 : z ∈ Ω
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show z ∈ Q ∩ Ω from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun (h : z ∈ Q ∩ Ω) => h2 h.2), hzero_out z h2]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun (h : z ∈ Q ∩ Ω) => h1 h.1)]
    rw [hQ_inter]
    exact setIntegral_mono_set (intOn_of_contOn_compact hΩ.2.2.1 hG_cont.continuousOn)
      (Filter.Eventually.of_forall fun z => by positivity)
      (Filter.Eventually.of_forall fun z hz => hz.2)
  -- Per-slice 1D FTC + Cauchy-Schwarz bound
  have hslice_bd : ∀ y ∈ Set.Ioo (-r / 2) (r / 2),
      ∫ x in (-r / 2)..(r / 2), S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y) ≤
      (δ / c₀) * Real.sqrt (δ / c₀) * Real.sqrt (Eslice y) := by
    intro y hy
    let Sy : Set ℝ := {x : ℝ | |x| < r / 2 ∧ (x : ℂ) + (y : ℂ) * Complex.I ∈ Ω ∧
      ρ ((x : ℂ) + (y : ℂ) * Complex.I) < δ}
    have hSy_meas : MeasurableSet Sy :=
      ((isOpen_lt continuous_abs continuous_const).inter
        ((hΩ.1.preimage (Complex.continuous_ofReal.add continuous_const)).inter
          (isOpen_lt (hρ_cd.continuous.comp (Complex.continuous_ofReal.add continuous_const)) continuous_const))).measurableSet
    have hρ_mono : ∀ x₁ x₂ : ℝ, -r < x₁ → x₁ ≤ x₂ → x₂ < r →
        c₀ * (x₂ - x₁) ≤ ρ ((x₂ : ℂ) + (y : ℂ) * Complex.I) - ρ ((x₁ : ℂ) + (y : ℂ) * Complex.I) := by
      intro x₁ x₂ hx₁ h12 hx₂
      have hy_lt : |y| < r := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
      by_cases heq : x₁ = x₂
      · subst heq; simp
      · have hlt : x₁ < x₂ := lt_of_le_of_ne h12 heq
        have hhd : ∀ x ∈ Set.Icc x₁ x₂,
            HasDerivAt (fun s : ℝ => ρ ((s : ℂ) + (y : ℂ) * Complex.I))
              (dx ρ ((x : ℂ) + (y : ℂ) * Complex.I)) x := fun x _ => by
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
          have hc := (hρ_cd.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt x hlin
          rwa [← dx_eq_fderiv (hρ_cd.differentiable smTop_ne_zero _)] at hc
        obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (fun s : ℝ => ρ ((s : ℂ) + (y : ℂ) * Complex.I)) hlt
          (fun x hx => (hhd x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hhd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
        rw [(hhd ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at hmv
        have hlb := hdx_lb ((ξ : ℂ) + (y : ℂ) * Complex.I)
          (by simpa [abs_lt] using ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
          (by simpa using hy_lt)
        have := (eq_div_iff (by linarith : x₂ - x₁ ≠ 0)).mp hmv
        nlinarith
    have hpt_bd : ∀ x ∈ Sy, |U ((x : ℂ) + (y : ℂ) * Complex.I)| ≤
        Real.sqrt (δ / c₀) * Real.sqrt (Eslice y) := fun x hx => by
      have hx_lt : |x| < r / 2 := hx.1
      have hy_lt : |y| < r := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have hx_pos : 0 < ρ ((x : ℂ) + (y : ℂ) * Complex.I) :=
        (hiff _ (by simpa [abs_lt] using ⟨by linarith [(abs_lt.mp hx_lt).1], by linarith [(abs_lt.mp hx_lt).2]⟩)
          (by simpa using hy_lt)).mp hx.2.1
      have hleft_lt : -r < x - δ / c₀ := by linarith [(abs_lt.mp hx_lt).1, hδr]
      have hx_r : x < r := by linarith [(abs_lt.mp hx_lt).2]
      have hρ_left : ρ (((x - δ / c₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) < 0 := by
        have hm := hρ_mono (x - δ / c₀) x hleft_lt (by linarith [div_pos hδ hc₀]) hx_r
        have hmul : c₀ * (δ / c₀) = δ := mul_div_cancel₀ δ hc₀.ne'
        linarith [hx.2.2]
      have hcont_ρ : ContinuousOn (fun s : ℝ => ρ ((s : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (x - δ / c₀) x) :=
        (hρ_cd.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
      obtain ⟨a, ha_mem, ha0⟩ := intermediate_value_Icc (by linarith [div_pos hδ hc₀] : x - δ / c₀ ≤ x) hcont_ρ
        ⟨hρ_left.le, hx_pos.le⟩
      have ha_not : (a : ℂ) + (y : ℂ) * Complex.I ∉ Ω := fun hmem => by
        have hgt := (hiff _ (by simpa [abs_lt] using ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩)
          (by simpa using hy_lt)).mp hmem
        linarith
      have hUa : U ((a : ℂ) + (y : ℂ) * Complex.I) = 0 := hU_zero_of_not _ ha_not
      have hftc : ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) =
          U ((x : ℂ) + (y : ℂ) * Complex.I) - U ((a : ℂ) + (y : ℂ) * Complex.I) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => U ((s : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun s : ℝ => dx U ((s : ℂ) + (y : ℂ) * Complex.I))
          (fun s _ => by
            have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 s := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((y : ℂ) * Complex.I)
            have hc := (hU_cd.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt s hlin
            rwa [← dx_eq_fderiv (hU_cd.differentiable smTop_ne_zero _)] at hc)
          (((contDiff_dx hU_cd).continuous.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable (μ := volume) a x)
      rw [hUa, sub_zero] at hftc
      have hcs : (∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) ^ 2 ≤
          (x - a) * ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
        have hdx_c : Continuous (fun s : ℝ => dx U ((s : ℂ) + (y : ℂ) * Complex.I)) :=
          (contDiff_dx hU_cd).continuous.comp (Complex.continuous_ofReal.add continuous_const)
        have hnn : ∀ t : ℝ, 0 ≤ ∫ s in a..x, (|dx U ((s : ℂ) + (y : ℂ) * Complex.I)| - t) ^ 2 := fun t =>
          intervalIntegral.integral_nonneg ha_mem.2 fun s _ => sq_nonneg _
        have hexp : ∀ t : ℝ, ∫ s in a..x, (|dx U ((s : ℂ) + (y : ℂ) * Complex.I)| - t) ^ 2 =
            (∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) -
            2 * t * (∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) + t ^ 2 * (x - a) := fun t => by
          have heq : (fun s : ℝ => (|dx U ((s : ℂ) + (y : ℂ) * Complex.I)| - t) ^ 2) =
              fun s : ℝ => (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
                2 * t * |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) + t ^ 2 := by
            ext s; rw [sub_sq, sq_abs]; ring
          have hsub_i := intervalIntegral.integral_sub (μ := volume) (a := a) (b := x)
            (f := fun s : ℝ => dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2)
            (g := fun s : ℝ => 2 * t * |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|)
            ((hdx_c.pow 2).intervalIntegrable a x) ((hdx_c.abs.const_mul (2 * t)).intervalIntegrable a x)
          have hadd_i := intervalIntegral.integral_add (μ := volume) (a := a) (b := x)
            (f := fun s : ℝ => dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 - 2 * t * |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|)
            (g := fun _ : ℝ => t ^ 2)
            (((hdx_c.pow 2).sub (hdx_c.abs.const_mul (2 * t))).intervalIntegrable a x) intervalIntegrable_const
          rw [show (∫ s in a..x, (|dx U ((s : ℂ) + (y : ℂ) * Complex.I)| - t) ^ 2) =
                ∫ s in a..x, (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 - 2 * t * |dx U ((s : ℂ) + (y : ℂ) * Complex.I)| + t ^ 2) from
              congrArg (fun f => ∫ s in a..x, f s) heq,
            hadd_i, hsub_i, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
        by_cases hxa : x - a = 0
        · have heq : a = x := by linarith
          subst heq; simp
        · have hxap : 0 < x - a := lt_of_le_of_ne (by linarith [ha_mem.2]) (Ne.symm hxa)
          have hq := hnn ((∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) / (x - a))
          rw [hexp] at hq
          have : (∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) ^ 2 / (x - a) ≤
              ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 := by
            field_simp [hxap.ne'] at hq ⊢; linarith
          exact (div_le_iff₀' hxap).mp this
      have hint_le : ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤ Eslice y := by
        have hg_c : Continuous (fun s : ℝ => dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
            dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) :=
          hG_cont.comp (Complex.continuous_ofReal.add continuous_const)
        have ha_gt : -r ≤ a := by linarith [ha_mem.1, hleft_lt]
        have hx_le : x ≤ r := hx_r.le
        have h1 : ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 ≤
            ∫ s in a..x, (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 + dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) :=
          intervalIntegral.integral_mono_on ha_mem.2
            ((((contDiff_dx hU_cd).continuous.comp (Complex.continuous_ofReal.add continuous_const)).pow 2).intervalIntegrable a x)
            (hg_c.intervalIntegrable a x) fun s _ => by linarith [sq_nonneg (dy U ((s : ℂ) + (y : ℂ) * Complex.I))]
        have h2 : ∫ s in a..x, (dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 + dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2) ≤ Eslice y := by
          dsimp [Eslice]
          set g : ℝ → ℝ := fun s => dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 + dy U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2
          have h1' := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
            (hg_c.intervalIntegrable (-r) a) (hg_c.intervalIntegrable a x)
          have h2' := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
            (hg_c.intervalIntegrable (-r) x) (hg_c.intervalIntegrable x r)
          have hn1 : 0 ≤ ∫ s in (-r)..a, g s := intervalIntegral.integral_nonneg ha_gt fun s _ => by positivity
          have hn2 : 0 ≤ ∫ s in x..r, g s := intervalIntegral.integral_nonneg hx_le fun s _ => by positivity
          linarith
        exact h1.trans h2
      have habs_le : |U ((x : ℂ) + (y : ℂ) * Complex.I)| ≤ ∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)| := by
        rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs ha_mem.2
      have hsq : |U ((x : ℂ) + (y : ℂ) * Complex.I)| ^ 2 ≤ (δ / c₀) * Eslice y := by
        calc |U ((x : ℂ) + (y : ℂ) * Complex.I)| ^ 2
            ≤ (∫ s in a..x, |dx U ((s : ℂ) + (y : ℂ) * Complex.I)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ ≤ (x - a) * ∫ s in a..x, dx U ((s : ℂ) + (y : ℂ) * Complex.I) ^ 2 := hcs
          _ ≤ (δ / c₀) * Eslice y := mul_le_mul (by linarith [ha_mem.1]) hint_le
              (intervalIntegral.integral_nonneg ha_mem.2 fun _ _ => sq_nonneg _) (by positivity)
      rw [← Real.sqrt_mul (by positivity : 0 ≤ δ / c₀)]
      exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity))).mpr hsq
    have hvol_Sy : (volume Sy).toReal ≤ δ / c₀ := by
      by_cases hne : Sy.Nonempty
      · have hbdd : BddBelow Sy := ⟨-r / 2, fun x hx => by linarith [(abs_lt.mp hx.1).1]⟩
        let a₀ := sInf Sy
        have hsub_I : Sy ⊆ Set.Icc a₀ (a₀ + δ / c₀) := fun x hx => by
          refine ⟨csInf_le hbdd hx, ?_⟩
          by_contra hgt; push Not at hgt
          obtain ⟨x₁, hx₁, hx₁_lt⟩ := (csInf_lt_iff hbdd hne).mp (by linarith : a₀ < x - δ / c₀)
          have hx₁_r : -r < x₁ := by linarith [(abs_lt.mp hx₁.1).1]
          have hx_r : x < r := by linarith [(abs_lt.mp hx.1).2]
          have hm := hρ_mono x₁ x hx₁_r (by linarith [div_pos hδ hc₀]) hx_r
          have hhy : |y| < r := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
          have hx₁_pos : 0 < ρ ((x₁ : ℂ) + (y : ℂ) * Complex.I) :=
            (hiff _ (by simpa [abs_lt] using ⟨by linarith [(abs_lt.mp hx₁.1).1], by linarith [(abs_lt.mp hx₁.1).2]⟩)
              (by simpa using hhy)).mp hx₁.2.1
          have : c₀ * (δ / c₀) = δ := mul_div_cancel₀ δ hc₀.ne'
          nlinarith [hx.2.2, hx₁_lt, hx₁_pos]
        have hle := measure_mono hsub_I (μ := volume)
        rw [Real.volume_Icc] at hle
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
          (by rw [ENNReal.toReal_ofReal (by linarith [div_pos hδ hc₀] : 0 ≤ a₀ + δ / c₀ - a₀)]; ring)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.toReal_zero]; positivity
    have hslice_eq : (fun x : ℝ => S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y)) =
        Sy.indicator (fun x => |U ((x : ℂ) + (y : ℂ) * Complex.I)|) := by
      ext x
      have hiff_mem : (x, y) ∈ S' ↔ x ∈ Sy := by
        constructor
        · rintro ⟨z, hz, hze⟩
          have hre : z.re = x := by simpa [Complex.measurableEquivRealProd] using congrArg Prod.fst hze
          have him : z.im = y := by simpa [Complex.measurableEquivRealProd] using congrArg Prod.snd hze
          have hzeq : (x : ℂ) + (y : ℂ) * Complex.I = z := by rw [← hre, ← him, Complex.re_add_im]
          exact ⟨hre ▸ hz.1, hzeq ▸ hz.2.2.1, hzeq ▸ hz.2.2.2⟩
        · intro hx
          refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ⟨by simpa using hx.1,
            by simpa [abs_lt] using ⟨by linarith [hy.1], by linarith [hy.2]⟩, hx.2.1, hx.2.2⟩, by
              apply Prod.ext <;> simp [Complex.measurableEquivRealProd]⟩
      by_cases hx : x ∈ Sy
      · rw [Set.indicator_of_mem (hiff_mem.mpr hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (mt hiff_mem.mp hx), Set.indicator_of_notMem hx]
    rw [intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2)]
    rw [hslice_eq]
    have hconst_le : ∫ x in Set.Ioc (-r / 2) (r / 2), Sy.indicator (fun x => |U ((x : ℂ) + (y : ℂ) * Complex.I)|) x ≤
        ∫ x in Sy, (Real.sqrt (δ / c₀) * Real.sqrt (Eslice y)) := by
      have h1 : ∫ x in Set.Ioc (-r / 2) (r / 2), Sy.indicator (fun x => |U ((x : ℂ) + (y : ℂ) * Complex.I)|) x ≤
          ∫ x in Sy, |U ((x : ℂ) + (y : ℂ) * Complex.I)| := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator hSy_meas]
        have hUi : Integrable (Sy.indicator fun x => |U ((x : ℂ) + (y : ℂ) * Complex.I)|) := by
          have hsub : Sy ⊆ Set.Icc (-r / 2) (r / 2) := fun x hx =>
            ⟨by linarith [(abs_lt.mp hx.1).1], by linarith [(abs_lt.mp hx.1).2]⟩
          exact (integrable_indicator_iff hSy_meas).mpr
            (((hU_cd.continuous.abs.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.integrableOn_compact
              isCompact_Icc).mono_set hsub)
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by
            change 0 ≤ (Set.Ioc (-r / 2) (r / 2)).indicator (Sy.indicator fun x => |U ((x : ℂ) + (y : ℂ) * Complex.I)|) x
            by_cases h : x ∈ Set.Ioc (-r / 2) (r / 2)
            · rw [Set.indicator_of_mem h]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
            · rw [Set.indicator_of_notMem h]) hUi
          (Filter.Eventually.of_forall fun x => by
            by_cases h : x ∈ Set.Ioc (-r / 2) (r / 2)
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
      have h2 : ∫ x in Sy, |U ((x : ℂ) + (y : ℂ) * Complex.I)| ≤
          ∫ _ in Sy, (Real.sqrt (δ / c₀) * Real.sqrt (Eslice y)) := by
        have hsub : Sy ⊆ Set.Icc (-r / 2) (r / 2) := fun x hx =>
          ⟨by linarith [(abs_lt.mp hx.1).1], by linarith [(abs_lt.mp hx.1).2]⟩
        have hvol_lt : volume Sy < ⊤ := (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        exact setIntegral_mono_on
          (((hU_cd.continuous.abs.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set hsub)
          (integrableOn_const hvol_lt.ne) hSy_meas hpt_bd
      exact h1.trans h2
    rw [setIntegral_const, smul_eq_mul] at hconst_le
    exact hconst_le.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hvol_Sy (by positivity))
  -- Combine via Cauchy-Schwarz in `y ∈ [-r/2, r/2]`
  have hcs_y : (∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y)) ^ 2 ≤
      r * ∫ y in (-r / 2)..(r / 2), Eslice y := by
    have hsq_c : Continuous (fun y : ℝ => Real.sqrt (Eslice y)) := hEslice_cont.sqrt
    have hnn : ∀ t : ℝ, 0 ≤ ∫ y in (-r / 2)..(r / 2), (Real.sqrt (Eslice y) - t) ^ 2 := fun t =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hE_nn : ∀ y : ℝ, 0 ≤ Eslice y := fun y =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hexp : ∀ t : ℝ, ∫ y in (-r / 2)..(r / 2), (Real.sqrt (Eslice y) - t) ^ 2 =
        (∫ y in (-r / 2)..(r / 2), Eslice y) - 2 * t * (∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y)) + t ^ 2 * r := fun t => by
      have heq : (fun y : ℝ => (Real.sqrt (Eslice y) - t) ^ 2) =
          fun y => (Eslice y - 2 * t * Real.sqrt (Eslice y)) + t ^ 2 := by
        ext y; rw [sub_sq, Real.sq_sqrt (hE_nn y)]; ring
      have hsub_i := intervalIntegral.integral_sub (μ := volume) (a := -r / 2) (b := r / 2)
        (f := Eslice) (g := fun y : ℝ => 2 * t * Real.sqrt (Eslice y))
        (hEslice_cont.intervalIntegrable _ _) ((hsq_c.const_mul (2 * t)).intervalIntegrable _ _)
      have hadd_i := intervalIntegral.integral_add (μ := volume) (a := -r / 2) (b := r / 2)
        (f := fun y : ℝ => Eslice y - 2 * t * Real.sqrt (Eslice y)) (g := fun _ : ℝ => t ^ 2)
        ((hEslice_cont.sub (hsq_c.const_mul (2 * t))).intervalIntegrable _ _) intervalIntegrable_const
      rw [show (∫ y in (-r / 2)..(r / 2), (Real.sqrt (Eslice y) - t) ^ 2) =
            ∫ y in (-r / 2)..(r / 2), (Eslice y - 2 * t * Real.sqrt (Eslice y) + t ^ 2) from
          congrArg (fun f => ∫ y in (-r / 2)..(r / 2), f y) heq,
        hadd_i, hsub_i, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hq := hnn ((∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y)) / r)
    rw [hexp] at hq
    have : (∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y)) ^ 2 / r ≤ ∫ y in (-r / 2)..(r / 2), Eslice y := by
      field_simp [hr.ne'] at hq ⊢; linarith
    exact (div_le_iff₀' hr).mp this
  have hsqrt_y : ∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y) ≤
      Real.sqrt r * Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := by
    rw [← Real.sqrt_mul hr.le]
    exact (Real.le_sqrt (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _)
      (mul_nonneg hr.le (setIntegral_nonneg hΩ.1.measurableSet fun _ _ => by positivity))).mpr
      (hcs_y.trans (mul_le_mul_of_nonneg_left hEslice_int_le hr.le))
  rw [hL_eq]
  have hF_int_y : IntervalIntegrable (fun y => ∫ x in (-r / 2)..(r / 2),
      S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y)) volume (-r / 2) (r / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -r / 2 ≤ r / 2)]
    have hF_int : Integrable (S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      have hU_S : IntegrableOn (fun z => |U z|) S :=
        (intOn_of_contOn_compact hΩ.2.2.1 hU_cd.continuous.abs.continuousOn).mono_set hS_sub
      have hcomp : Integrable (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|)
          (Complex.measurableEquivRealProd z)) := by
        have heq : (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|)
            (Complex.measurableEquivRealProd z)) = S.indicator (fun z => |U z|) := by
          ext z; by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem (⟨z, hz, rfl⟩ : _ ∈ S'), Set.indicator_of_mem hz]
            dsimp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
            exact congrArg (fun w => |U w|) (Complex.re_add_im z)
          · have hz' : Complex.measurableEquivRealProd z ∉ S' := fun ⟨w, hw, hwe⟩ =>
              hz (Complex.measurableEquivRealProd.injective hwe ▸ hw)
            rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
        rw [heq]; exact (integrable_indicator_iff hS_meas).mpr hU_S
      exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp hcomp
    have hpy : Integrable (fun y => ∫ x : ℝ, S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y)) :=
      hF_int.integral_prod_right
    refine (hpy.integrableOn).congr_fun (fun y _ => ?_) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioc (-r / 2) (r / 2)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      change S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y) = 0
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨z, hz, hze⟩
      have hx_eq : z.re = x := by simpa [Complex.measurableEquivRealProd] using congrArg Prod.fst hze
      exact hx ⟨by linarith [(abs_lt.mp (hx_eq ▸ hz.1)).1], by linarith [(abs_lt.mp (hx_eq ▸ hz.1)).2]⟩
  calc ∫ y in (-r / 2)..(r / 2), ∫ x in (-r / 2)..(r / 2),
          S'.indicator (fun p => |U ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)|) (x, y)
      ≤ ∫ y in (-r / 2)..(r / 2), (δ / c₀) * Real.sqrt (δ / c₀) * Real.sqrt (Eslice y) := by
        rw [intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2),
          intervalIntegral.integral_of_le (by linarith : -r / 2 ≤ r / 2),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_on
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -r / 2 ≤ r / 2)).mp hF_int_y).mono_set Set.Ioo_subset_Ioc_self)
          ((hEslice_cont.sqrt.const_mul _).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
          measurableSet_Ioo hslice_bd
    _ = (δ / c₀) * Real.sqrt (δ / c₀) * ∫ y in (-r / 2)..(r / 2), Real.sqrt (Eslice y) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (δ / c₀) * Real.sqrt (δ / c₀) * (Real.sqrt r * Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_y (by positivity)
    _ = (δ / c₀) * Real.sqrt (δ / c₀) * Real.sqrt r * Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := by ring

private lemma unitRot_mp (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ => u * z) volume volume := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => u * z
      map_add' := fun a b => mul_add u a b
      map_smul' := fun r a => by simp [Complex.real_smul]; ring
      invFun := fun z => star u * z
      left_inv := fun z => by
        dsimp only
        have hu1 : star u * u = 1 := by
          rw [mul_comm, show star u = starRingEnd ℂ u from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
        rw [← mul_assoc, hu1, one_mul]
      right_inv := fun z => by
        dsimp only
        have hu1 : u * star u = 1 := by
          rw [show star u = starRingEnd ℂ u from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
        rw [← mul_assoc, hu1, one_mul]
      norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  exact L.measurePreserving

private lemma dx_comp_aff {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ u z : ℂ) :
    dx (fun w => f (z₀ + u * w)) z = u.re * dx f (z₀ + u * z) + u.im * dy f (z₀ + u * z) := by
  have hlin : HasDerivAt (fun t : ℝ => z₀ + u * (z + (t : ℂ))) u 0 := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z).const_mul u |>.const_add z₀
    simpa using h1
  have hdf : HasFDerivAt f (fderiv ℝ f (z₀ + u * z)) (z₀ + u * (z + ((0 : ℝ) : ℂ))) := by
    simpa using (hf.differentiable smTop_ne_zero _).hasFDerivAt
  change deriv (f ∘ fun t : ℝ => z₀ + u * (z + (t : ℂ))) 0 = _
  rw [(hdf.comp_hasDerivAt 0 hlin).deriv]
  have hv : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  have hf_eq : fderiv ℝ f (z₀ + u * z) u = u.re * dx f (z₀ + u * z) + u.im * dy f (z₀ + u * z) := by
    calc fderiv ℝ f (z₀ + u * z) u
        = fderiv ℝ f (z₀ + u * z) (u.re • (1 : ℂ) + u.im • Complex.I) := congrArg _ hv
      _ = u.re * fderiv ℝ f (z₀ + u * z) 1 + u.im * fderiv ℝ f (z₀ + u * z) Complex.I := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = u.re * dx f (z₀ + u * z) + u.im * dy f (z₀ + u * z) := by
          rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]
  exact hf_eq

private lemma dy_comp_aff {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z₀ u z : ℂ) :
    dy (fun w => f (z₀ + u * w)) z = -u.im * dx f (z₀ + u * z) + u.re * dy f (z₀ + u * z) := by
  have hlin : HasDerivAt (fun t : ℝ => z₀ + u * (z + Complex.I * (t : ℂ))) (u * Complex.I) 0 := by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z).const_mul u |>.const_add z₀
    simpa using h1
  have hdf : HasFDerivAt f (fderiv ℝ f (z₀ + u * z)) (z₀ + u * (z + Complex.I * ((0 : ℝ) : ℂ))) := by
    simpa using (hf.differentiable smTop_ne_zero _).hasFDerivAt
  change deriv (f ∘ fun t : ℝ => z₀ + u * (z + Complex.I * (t : ℂ))) 0 = _
  rw [(hdf.comp_hasDerivAt 0 hlin).deriv]
  have hv : u * Complex.I = (-u.im) • (1 : ℂ) + u.re • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]

lemma l1_strip_bound_rot {Ω : Set ℂ} (hΩ : SmoothDom Ω) {ρ U : ℂ → ℝ}
    {z₀ u : ℂ} (hu : ‖u‖ = 1) {r c₀ δ : ℝ}
    (hr : 0 < r) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδr : δ / c₀ ≤ r / 4)
    (hρ_cd : ContDiff ℝ smTop ρ) (hU_cd : ContDiff ℝ smTop U) (hU_ts : tsupport U ⊆ Ω)
    (hdir_lb : ∀ z ∈ Metric.ball z₀ (2 * r), c₀ ≤ u.re * dx ρ z + u.im * dy ρ z)
    (hiff : ∀ z ∈ Metric.ball z₀ (2 * r), z ∈ Ω ↔ 0 < ρ z) :
    ∫ z in {z ∈ Metric.ball z₀ (r / 2) | z ∈ Ω ∧ ρ z < δ}, |U z| ≤
      (δ / c₀) * Real.sqrt (δ / c₀) * Real.sqrt r *
        Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := by
  let φ : ℂ → ℂ := fun w => z₀ + u * w
  let φinv : ℂ → ℂ := fun z => star u * (z - z₀)
  have hu1_l : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hu1_r : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hinv_l : ∀ w, φinv (φ w) = w := fun w => by
    dsimp [φ, φinv]; rw [add_sub_cancel_left, ← mul_assoc, hu1_l, one_mul]
  have hinv_r : ∀ z, φ (φinv z) = z := fun z => by
    dsimp [φ, φinv]; rw [← mul_assoc, hu1_r, one_mul, add_sub_cancel]
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume z₀).comp (unitRot_mp u hu)
  let hhe : Homeomorph ℂ ℂ := ⟨⟨φ, φinv, hinv_l, hinv_r⟩,
    continuous_const.add (continuous_const.mul continuous_id),
    continuous_const.mul (continuous_id.sub continuous_const)⟩
  have hhe_coe : (hhe : ℂ → ℂ) = φ := rfl
  have hφ_emb : MeasurableEmbedding φ := hhe_coe ▸ hhe.measurableEmbedding
  have hφ_dist : ∀ w, dist (φ w) z₀ = ‖w‖ := fun w => by
    dsimp [φ]; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hu, one_mul]
  let Ω' : Set ℂ := φ ⁻¹' Ω
  have hφ_cd : ContDiff ℝ smTop φ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hΩ'_sm : SmoothDom Ω' := by
    have hcl : closure Ω' = φ ⁻¹' closure Ω := by
      change closure (hhe ⁻¹' Ω) = hhe ⁻¹' closure Ω; exact (hhe.preimage_closure Ω).symm
    have hfr : frontier Ω' = φ ⁻¹' frontier Ω := by
      change frontier (hhe ⁻¹' Ω) = hhe ⁻¹' frontier Ω; exact (hhe.preimage_frontier Ω).symm
    refine ⟨hΩ.1.preimage (hhe_coe ▸ hhe.continuous), ?_, ?_, ?_⟩
    · have : Ω' = hhe.symm '' Ω := by
        ext w; constructor
        · intro hw; exact ⟨φ w, hw, hinv_l w⟩
        · rintro ⟨x, hx, rfl⟩; change φ (φinv x) ∈ Ω; rwa [hinv_r]
      rw [this]; exact hΩ.2.1.image _ hhe.symm.continuous.continuousOn
    · rw [hcl]
      have : φ ⁻¹' closure Ω = hhe.symm '' closure Ω := by
        ext w; constructor
        · intro hw; exact ⟨φ w, hw, hinv_l w⟩
        · rintro ⟨x, hx, rfl⟩; change φ (φinv x) ∈ closure Ω; rwa [hinv_r]
      rw [this]; exact hΩ.2.2.1.image hhe.symm.continuous
    · intro w hw
      obtain ⟨f, rf, hrf, hfc, hfz, hfg, hfi⟩ := hΩ.2.2.2 (φ w) (by rwa [hfr] at hw)
      refine ⟨fun x => f (φ x), rf, hrf, hfc.comp hφ_cd, hfz, ?_, fun x hx => ?_⟩
      · rw [dx_comp_aff hfc, dy_comp_aff hfc]
        by_contra hboth; push Not at hboth
        have hns : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu; rw [Complex.sq_norm] at this
          simpa [Complex.normSq_apply, sq] using this
        have hx0 : dx f (φ w) = 0 := by
          calc dx f (φ w) = (u.re ^ 2 + u.im ^ 2) * dx f (φ w) := by rw [hns, one_mul]
            _ = u.re * (u.re * dx f (z₀ + u * w) + u.im * dy f (z₀ + u * w)) -
                u.im * (-u.im * dx f (z₀ + u * w) + u.re * dy f (z₀ + u * w)) := by dsimp [φ]; ring
            _ = 0 := by rw [hboth.1, hboth.2]; ring
        have hy0 : dy f (φ w) = 0 := by
          calc dy f (φ w) = (u.re ^ 2 + u.im ^ 2) * dy f (φ w) := by rw [hns, one_mul]
            _ = u.im * (u.re * dx f (z₀ + u * w) + u.im * dy f (z₀ + u * w)) +
                u.re * (-u.im * dx f (z₀ + u * w) + u.re * dy f (z₀ + u * w)) := by dsimp [φ]; ring
            _ = 0 := by rw [hboth.1, hboth.2]; ring
        exact hfg.elim (fun h => h hx0) (fun h => h hy0)
      · exact hfi (φ x) (by
          rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
          have : φ x - φ w = u * (x - w) := by dsimp [φ]; ring
          rw [this, norm_mul, hu, one_mul]; exact hx)
  have hQ_ball : ∀ w : ℂ, |w.re| < r → |w.im| < r → φ w ∈ Metric.ball z₀ (2 * r) := fun w h1 h2 => by
    rw [Metric.mem_ball, hφ_dist]
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hr1 : w.re ^ 2 < r ^ 2 := by
      have := pow_lt_pow_left₀ h1 (abs_nonneg w.re) two_ne_zero; rwa [sq_abs] at this
    have hr2 : w.im ^ 2 < r ^ 2 := by
      have := pow_lt_pow_left₀ h2 (abs_nonneg w.im) two_ne_zero; rwa [sq_abs] at this
    have : ‖w‖ ^ 2 < (2 * r) ^ 2 := by nlinarith
    nlinarith [norm_nonneg w]
  have hts' : tsupport (fun w => U (φ w)) ⊆ Ω' := fun w hw => by
    have hcl : φ '' tsupport (fun x => U (φ x)) ⊆ tsupport U := by
      have hsup : φ '' (Function.support (fun x => U (φ x))) ⊆ Function.support U := by
        rintro _ ⟨x, hx, rfl⟩; exact hx
      rw [tsupport]
      change hhe '' closure (Function.support fun x => U (φ x)) ⊆ tsupport U
      rw [hhe.image_closure]; exact closure_mono hsup
    exact hU_ts (hcl ⟨w, hw, rfl⟩)
  have hunit := l1_strip_bound_unit hΩ'_sm (ρ := fun w => ρ (φ w)) (U := fun w => U (φ w))
    hr hc₀ hδ hδr (hρ_cd.comp hφ_cd) (hU_cd.comp hφ_cd) hts'
    (fun w h1 h2 => by rw [dx_comp_aff hρ_cd]; exact hdir_lb (φ w) (hQ_ball w h1 h2))
    (fun w h1 h2 => hiff (φ w) (hQ_ball w h1 h2))
  let S' : Set ℂ := {w : ℂ | |w.re| < r / 2 ∧ |w.im| < r / 2 ∧ w ∈ Ω' ∧ ρ (φ w) < δ}
  let S : Set ℂ := {z ∈ Metric.ball z₀ (r / 2) | z ∈ Ω ∧ ρ z < δ}
  have hsub : φ ⁻¹' S ⊆ S' := fun w hw => by
    have hn : ‖w‖ < r / 2 := by rw [← hφ_dist w]; exact Metric.mem_ball.mp hw.1
    exact ⟨(Complex.abs_re_le_norm w).trans_lt hn, (Complex.abs_im_le_norm w).trans_lt hn, hw.2.1, hw.2.2⟩
  have hgrad_eq : ∀ w : ℂ, dx (fun x => U (φ x)) w ^ 2 + dy (fun x => U (φ x)) w ^ 2 =
      dx U (φ w) ^ 2 + dy U (φ w) ^ 2 := fun w => by
    rw [dx_comp_aff hU_cd, dy_comp_aff hU_cd]
    have hns : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu; rw [Complex.sq_norm] at this
      simpa [Complex.normSq_apply, sq] using this
    calc _ = (u.re ^ 2 + u.im ^ 2) * (dx U (φ w) ^ 2 + dy U (φ w) ^ 2) := by ring
      _ = _ := by rw [hns, one_mul]
  have hlhs_le : ∫ z in S, |U z| ≤ ∫ w in S', |U (φ w)| := by
    rw [← hφ_mp.setIntegral_preimage_emb hφ_emb (fun z => |U z|) S]
    have hU'_int : IntegrableOn (fun w => |U (φ w)|) S' :=
      (intOn_of_contOn_compact hΩ'_sm.2.2.1 (hU_cd.comp hφ_cd).continuous.abs.continuousOn).mono_set
        (fun _ hw => hw.2.2.1)
    exact setIntegral_mono_set hU'_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hrhs_eq : ∫ w in Ω', dx (fun x => U (φ x)) w ^ 2 + dy (fun x => U (φ x)) w ^ 2 =
      ∫ z in Ω, dx U z ^ 2 + dy U z ^ 2 := by
    calc ∫ w in Ω', dx (fun x => U (φ x)) w ^ 2 + dy (fun x => U (φ x)) w ^ 2
        = ∫ w in φ ⁻¹' Ω, (dx U (φ w) ^ 2 + dy U (φ w) ^ 2) :=
          setIntegral_congr_fun hΩ'_sm.1.measurableSet fun w _ => hgrad_eq w
      _ = ∫ z in Ω, dx U z ^ 2 + dy U z ^ 2 :=
          hφ_mp.setIntegral_preimage_emb hφ_emb (fun z => dx U z ^ 2 + dy U z ^ 2) Ω
  exact hlhs_le.trans (hunit.trans_eq (by rw [hrhs_eq]))

private lemma setIntegral_biUnion_finset_le_nn {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) {S : β → Set α} (hSm : ∀ b, MeasurableSet (S b))
    (t : Finset β) (hSi : ∀ b ∈ t, IntegrableOn f (S b) μ) :
    ∫ x in ⋃ b ∈ t, S b, f x ∂μ ≤ ∑ b ∈ t, ∫ x in S b, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have h1 : IntegrableOn f (S a) μ := hSi a (Finset.mem_insert_self a s)
      have h2_each : ∀ b ∈ s, IntegrableOn f (S b) μ := fun b hb => hSi b (Finset.mem_insert_of_mem hb)
      have h2 : IntegrableOn f (⋃ b ∈ s, S b) μ := integrableOn_finset_iUnion.mpr h2_each
      have hm_t : MeasurableSet (⋃ b ∈ s, S b) := s.measurableSet_biUnion fun b _ => hSm b
      have hle_u : ∫ x in S a ∪ ⋃ b ∈ s, S b, f x ∂μ ≤ (∫ x in S a, f x ∂μ) + ∫ x in ⋃ b ∈ s, S b, f x ∂μ := by
        rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hm_t.diff (hSm a))
          h1 (h2.mono_set Set.sdiff_subset)]
        exact add_le_add_right (setIntegral_mono_set h2 (Filter.Eventually.of_forall hf_nn)
          (Filter.Eventually.of_forall Set.sdiff_subset)) _
      linarith [ih h2_each]

lemma l1_strip_bound_global {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {ρ : ℂ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hρ_cd : ContDiff ℝ smTop ρ)
    (hfr : ∀ z ∈ frontier Ω, ρ z = 0 ∧ (dx ρ z ≠ 0 ∨ dy ρ z ≠ 0))
    (hiff : ∀ z : ℂ, Metric.infDist z (frontier Ω) < δ₀ → (z ∈ Ω ↔ 0 < ρ z)) :
    ∃ (δ₁ δ_max C_strip : ℝ), 0 < δ₁ ∧ δ₁ ≤ δ₀ / 2 ∧ δ₁ ≤ D.r / 4 ∧ 0 < δ_max ∧ 0 < C_strip ∧
      (∀ z : ℂ, Metric.infDist z (frontier Ω) ≤ δ₁ → ∀ i : Fin D.N, D.r / 2 ≤ dist z (D.zs i)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ_max → ∀ (U : ℂ → ℝ) (hU : IsTestFun D U),
        ∫ z in {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₁ ∧ ρ z < δ}, |U z| ≤
          C_strip * (δ * Real.sqrt δ) * ‖embedTest hΩ D U hU‖) := by
  classical
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_smoothDom hΩ
  have hfr_cpct : IsCompact (frontier Ω) :=
    hΩ.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ w ∈ frontier Ω, ∃ (u : ℂ) (r c₀ : ℝ),
      ‖u‖ = 1 ∧ 0 < r ∧ 0 < c₀ ∧ 2 * r ≤ δ₀ / 2 ∧
      (∀ z ∈ Metric.ball w (2 * r), c₀ ≤ u.re * dx ρ z + u.im * dy ρ z) ∧
      (∀ z ∈ Metric.ball w (2 * r), z ∈ Ω ↔ 0 < ρ z) := fun w hw => by
    have hgrad := (hfr w hw).2
    let u0 : ℂ := ((dx ρ w : ℝ) : ℂ) + ((dy ρ w : ℝ) : ℂ) * Complex.I
    have hnu : 0 < ‖u0‖ := norm_pos_iff.mpr fun h0 => by
      have hx : dx ρ w = 0 := by simpa [u0] using congrArg Complex.re h0
      have hy : dy ρ w = 0 := by simpa [u0] using congrArg Complex.im h0
      exact hgrad.elim (fun h => h hx) (fun h => h hy)
    let u : ℂ := ((‖u0‖⁻¹ : ℝ) : ℂ) * u0
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
    have hval : u.re * dx ρ w + u.im * dy ρ w = ‖u0‖ := by
      have hre : u.re = dx ρ w / ‖u0‖ := by
        dsimp [u, u0]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp [div_eq_inv_mul]
      have him : u.im = dy ρ w / ‖u0‖ := by
        dsimp [u, u0]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; simp [div_eq_inv_mul]
      rw [hre, him]
      have hsq : dx ρ w ^ 2 + dy ρ w ^ 2 = ‖u0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [u0]; simp [sq]
      field_simp [hnu.ne']; linarith
    have hcont : Continuous (fun z : ℂ => u.re * dx ρ z + u.im * dy ρ z) :=
      (continuous_const.mul (contDiff_dx hρ_cd).continuous).add (continuous_const.mul (contDiff_dy hρ_cd).continuous)
    obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) w (by linarith : ‖u0‖ / 2 < u.re * dx ρ w + u.im * dy ρ w)
    let r : ℝ := min (e / 2) (δ₀ / 4)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have h2r_le : 2 * r ≤ δ₀ / 2 := by linarith [min_le_right (e / 2) (δ₀ / 4)]
    have h2r_lt_e : 2 * r ≤ e := by linarith [min_le_left (e / 2) (δ₀ / 4)]
    refine ⟨u, r, ‖u0‖ / 2, hu, hr, by linarith, h2r_le,
      fun z hz => (heb (Metric.ball_subset_ball h2r_lt_e hz)).le,
      fun z hz => hiff z ?_⟩
    have hd : dist z w < δ₀ := (Metric.mem_ball.mp hz).trans_le (by linarith)
    exact (Metric.infDist_le_dist_of_mem hw).trans_lt hd
  choose u r c₀ hu hr hc₀ h2r hdir hiff_b using fun (w : frontier Ω) => hloc w.1 w.2
  obtain ⟨F, hF⟩ := hfr_cpct.elim_finite_subcover (fun w : frontier Ω => Metric.ball w.1 (r w / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [hr ⟨z, hz⟩])⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨z, hz⟩ := hfr_ne
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (hF hz)
    exact ⟨w, hw⟩
  obtain ⟨δ_raw, hδ_raw, hδ_sub⟩ :=
    exists_infDist_tube hfr_cpct hfr_ne (isOpen_biUnion fun _ _ => Metric.isOpen_ball) hF
  let δ₁ : ℝ := min δ_raw (min (δ₀ / 2) (D.r / 4))
  have hδ₁ : 0 < δ₁ := lt_min hδ_raw (lt_min (by linarith) (by linarith [D.hr_pos]))
  have hδ₁_dist : ∀ z : ℂ, Metric.infDist z (frontier Ω) ≤ δ₁ → ∀ i : Fin D.N, D.r / 2 ≤ dist z (D.zs i) := by
    intro z hz i
    by_contra hlt; push Not at hlt
    obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff hfr_ne).mp (by linarith [D.hr_pos, min_le_right (δ₀ / 2) (D.r / 4), min_le_right δ_raw (min (δ₀ / 2) (D.r / 4))] :
      Metric.infDist z (frontier Ω) < D.r / 2)
    have hmem : y ∈ Ω := D.hball_sub i (Metric.mem_closedBall.mpr (by
      calc dist y (D.zs i) ≤ dist y z + dist z (D.zs i) := dist_triangle _ _ _
        _ = dist z y + dist z (D.zs i) := by rw [dist_comm]
        _ ≤ D.r := by linarith))
    exact hy.2 (hΩ.1.interior_eq.symm ▸ hmem)
  let δ_max : ℝ := F.inf' hF_ne (fun w => c₀ w * r w / 4)
  have hδ_max : 0 < δ_max := (Finset.lt_inf'_iff hF_ne).mpr fun w _ => by
    have := hr w; have := hc₀ w; positivity
  obtain ⟨k_hi, hk_hi, hk_bd⟩ := exists_k_max hΩ D
  obtain ⟨MP, hMP⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hP_cd.continuous.norm.continuousOn
  let M_P : ℝ := max MP 1
  have hM_P : 0 < M_P := lt_of_lt_of_le one_pos (le_max_right _ _)
  let w_lo : ℝ := (k_hi * M_P ^ 2)⁻¹
  have hw_lo : 0 < w_lo := inv_pos.mpr (mul_pos hk_hi (sq_pos_of_pos hM_P))
  let C_raw : ℝ := ∑ w ∈ F, (1 / c₀ w) * Real.sqrt (1 / c₀ w) * Real.sqrt (r w)
  have hC_raw_pos : 0 < C_raw := Finset.sum_pos
    (fun w _ => by have := hr w; have := hc₀ w; positivity) hF_ne
  let C_strip : ℝ := C_raw * Real.sqrt (2 * Real.pi / w_lo)
  refine ⟨δ₁, δ_max, C_strip, hδ₁, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hδ_max, by positivity, hδ₁_dist, ?_⟩
  intro δ hδ hδ_le U hU
  have hgrad_le_norm : Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) ≤
      Real.sqrt (2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖ := by
    have hinner := inner_embedTest hΩ D hU hU
    rw [real_inner_self_eq_norm_sq] at hinner
    have hchi_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * U z * U z :=
      mul_nonneg (by positivity) (setIntegral_nonneg hΩ.1.measurableSet fun z hz => by
        have := D.hχ_pos z (subset_closure hz); nlinarith [sq_nonneg (U z)])
    have hG_i : IntegrableOn (fun z => dx U z ^ 2 + dy U z ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (((contDiff_dx hU.1).continuous.pow 2).add ((contDiff_dy hU.1).continuous.pow 2)).continuousOn
    have hwG_i : IntegrableOn (fun z => wFun D z * (dx U z ^ 2 + dy U z ^ 2)) Ω := by
      have h0 := (memLp_packGrad hΩ D hU).integrable_sq
      have hle1 : (μw D).map (Prod.mk 1) ≤ μtot D :=
        (Measure.le_add_left (le_refl _)).trans (Measure.le_add_right (le_refl _))
      have hle2 : (μw D).map (Prod.mk 2) ≤ μtot D := Measure.le_add_left (le_refl _)
      have h1 := (integrable_map_measure (h0.mono_measure hle1).aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp
        (h0.mono_measure hle1)
      have h2 := (integrable_map_measure (h0.mono_measure hle2).aestronglyMeasurable measurable_prodMk_left.aemeasurable).mp
        (h0.mono_measure hle2)
      have hw_of : ∀ {f : ℂ → ℝ}, Integrable (fun z => f z ^ 2) (μw D) →
          Integrable (fun z => wFun D z * f z ^ 2) (volume.restrict Ω) := fun {f} hf => by
        unfold μw at hf
        have h' := (integrable_withDensity_iff_integrable_smul₀'
          (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))).aemeasurable
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
        refine (h'.const_mul (2 * Real.pi)).congr ?_
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
        have hwnn : 0 ≤ wFun D z := by
          unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
        dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hwnn)]; field_simp [Real.pi_pos.ne']
      have ha1 := hw_of (f := dx U) h1
      have ha2 := hw_of (f := dy U) h2
      exact (ha1.add ha2).congr (Filter.Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
    have hae_nz : ∀ᵐ z ∂volume.restrict Ω, z ∉ Set.range D.zs := by
      rw [ae_iff]; push Not
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq ((Set.finite_range D.zs).measure_zero volume)) bot_le
    have hlow : w_lo * ∫ z in Ω, (dx U z ^ 2 + dy U z ^ 2) ≤ ∫ z in Ω, wFun D z * (dx U z ^ 2 + dy U z ^ 2) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hG_i.const_mul w_lo) hwG_i ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hae_nz] with z hz hnz
      have hPz_pos : 0 < ‖D.P z‖ := by
        by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
        · exact lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hz) hfar)
        · push Not at hfar; obtain ⟨i, hi⟩ := hfar
          have hne : z ≠ D.zs i := fun heq => hnz ⟨i, heq.symm⟩
          have hlo := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
          exact lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hlo
      have hPz : ‖D.P z‖ ≤ M_P := by
        have h1 := hMP z (subset_closure hz)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hden : D.k z * ‖D.P z‖ ^ 2 ≤ k_hi * M_P ^ 2 :=
        mul_le_mul (hk_bd z (subset_closure hz)) (pow_le_pow_left₀ (norm_nonneg _) hPz 2) (sq_nonneg _) hk_hi.le
      have hpos : 0 < D.k z * ‖D.P z‖ ^ 2 := mul_pos (D.hk_pos z (subset_closure hz)) (sq_pos_of_pos hPz_pos)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hden) (by positivity)
    have hG_le : ∫ z in Ω, (dx U z ^ 2 + dy U z ^ 2) ≤ (2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖ ^ 2 := by
      have h1 : (2 * Real.pi)⁻¹ * (w_lo * ∫ z in Ω, (dx U z ^ 2 + dy U z ^ 2)) ≤ ‖embedTest hΩ D U hU‖ ^ 2 := by
        have h2 : (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (dx U z ^ 2 + dy U z ^ 2) ≤ ‖embedTest hΩ D U hU‖ ^ 2 := by
          have heq_w : ∫ z in Ω, wFun D z * (dx U z * dx U z + dy U z * dy U z) =
              ∫ z in Ω, wFun D z * (dx U z ^ 2 + dy U z ^ 2) := by congr 1; ext z; ring
          have hnn_w : 0 ≤ (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (dx U z ^ 2 + dy U z ^ 2) :=
            mul_nonneg (by positivity) (setIntegral_nonneg hΩ.1.measurableSet fun z hz =>
              mul_nonneg (by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))) (by positivity))
          have _ := hnn_w
          rw [heq_w] at hinner
          exact (le_add_of_nonneg_left hchi_nn).trans_eq hinner.symm
        exact (mul_le_mul_of_nonneg_left hlow (by positivity)).trans h2
      have hpos : 0 < (2 * Real.pi)⁻¹ * w_lo := by positivity
      calc ∫ z in Ω, (dx U z ^ 2 + dy U z ^ 2)
          ≤ ‖embedTest hΩ D U hU‖ ^ 2 / ((2 * Real.pi)⁻¹ * w_lo) := (le_div_iff₀' hpos).mpr (by linarith)
        _ = (2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖ ^ 2 := by field_simp [Real.pi_pos.ne', hw_lo.ne']
    calc Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2)
        ≤ Real.sqrt ((2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖ ^ 2) := Real.sqrt_le_sqrt hG_le
      _ = Real.sqrt (2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  let S : Set ℂ := {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₁ ∧ ρ z < δ}
  let Sw : frontier Ω → Set ℂ := fun w => {z ∈ Metric.ball w.1 (r w / 2) | z ∈ Ω ∧ ρ z < δ}
  have hS_sub : S ⊆ ⋃ w ∈ F, Sw w := fun z hz => by
    have hlt : Metric.infDist z (frontier Ω) < δ_raw := hz.2.1.trans_le (min_le_left _ _)
    obtain ⟨w, hwF, hwb⟩ := Set.mem_iUnion₂.mp (hδ_sub z hlt)
    exact Set.mem_iUnion₂.mpr ⟨w, hwF, hwb, hz.1, hz.2.2⟩
  have hU_int_Ω : IntegrableOn (fun z => |U z|) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 hU.1.continuous.abs.continuousOn
  have hSw_int : ∀ w ∈ F, IntegrableOn (fun z => |U z|) (Sw w) := fun w _ =>
    hU_int_Ω.mono_set (fun _ hz => hz.2.1)
  have hsum_le : ∫ z in S, |U z| ≤ ∑ w ∈ F, ∫ z in Sw w, |U z| :=
    (setIntegral_mono_set (integrableOn_finset_iUnion.mpr hSw_int)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall hS_sub)).trans
      (setIntegral_biUnion_finset_le_nn (fun _ => abs_nonneg _)
        (fun _ => (Metric.isOpen_ball.inter (hΩ.1.inter (isOpen_lt hρ_cd.continuous continuous_const))).measurableSet)
        F hSw_int)
  have hterm : ∀ w ∈ F, ∫ z in Sw w, |U z| ≤
      (1 / c₀ w) * Real.sqrt (1 / c₀ w) * Real.sqrt (r w) * (δ * Real.sqrt δ) *
        Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := fun w hw => by
    have hδr_w : δ / c₀ w ≤ r w / 4 := by
      have : δ ≤ c₀ w * r w / 4 := hδ_le.trans (Finset.inf'_le _ hw)
      exact (div_le_iff₀' (hc₀ w)).mpr (by linarith)
    have h := l1_strip_bound_rot hΩ (hu w) (hr w) (hc₀ w) hδ hδr_w hρ_cd hU.1 hU.2.2.1
      (hdir w) (hiff_b w)
    have hfac : (δ / c₀ w) * Real.sqrt (δ / c₀ w) =
        (1 / c₀ w) * Real.sqrt (1 / c₀ w) * (δ * Real.sqrt δ) := by
      rw [show δ / c₀ w = (1 / c₀ w) * δ by ring, Real.sqrt_mul (by have := hc₀ w; positivity)]; ring
    exact h.trans_eq (by rw [hfac]; ring)
  calc ∫ z in S, |U z|
      ≤ ∑ w ∈ F, (1 / c₀ w) * Real.sqrt (1 / c₀ w) * Real.sqrt (r w) * (δ * Real.sqrt δ) *
          Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) :=
        hsum_le.trans (Finset.sum_le_sum hterm)
    _ = C_raw * (δ * Real.sqrt δ) * Real.sqrt (∫ z in Ω, dx U z ^ 2 + dy U z ^ 2) := by
        simp_rw [← Finset.sum_mul]; rfl
    _ ≤ C_raw * (δ * Real.sqrt δ) * (Real.sqrt (2 * Real.pi / w_lo) * ‖embedTest hΩ D U hU‖) :=
        mul_le_mul_of_nonneg_left hgrad_le_norm (by positivity)
    _ = C_strip * (δ * Real.sqrt δ) * ‖embedTest hΩ D U hU‖ := by dsimp [C_strip]; ring

end GeoFreeBdy.WeightedX
