import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part083

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Close.Polygon
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core diamPoints IsEdgeT)
namespace E99Hoop.Close
open E99Hoop.SecOne
structure Round (A X : Finset R2d) (o : R2d) (R δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  small : 10000 * δ ≤ R
  big : 40 ≤ R
  diam : Metric.diam (A : Set R2d) = 2 * R
  inner : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set R2d)
  outer : ∀ x ∈ A, dist x o ≤ R + δ
theorem Round.nearRound {A X Y : Finset R2d} {o : R2d} {R δ : ℝ} (hr : Round A X o R δ) (hY : InConvexPosition Y) (h3 : 3 ≤ Y.card)
    (hYA : Y ⊆ A) (hXY : convexHull ℝ (X : Set R2d) ⊆ convexHull ℝ (Y : Set R2d)) : NearRound Y o R δ :=
  ⟨hY, h3, hr.nonneg, by linarith [hr.small, hr.nonneg], by linarith [hr.big], hr.inner.trans hXY, fun x hx => hr.outer x (hYA hx)⟩
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {X : Finset R2d} (hX : IsCell A X) {o : R2d} {R δ : ℝ}
  (hr : Round A X o R δ)
include h hX hr
omit h in
theorem nearRound_cell : NearRound X o R δ :=
  hr.nearRound hX.2.1 hX.three_le (hX.1.trans (Erdos99Lean.core_subset A)) subset_rfl
theorem next_mem {z b : R2d} (hs : IsSide X z b) (hzF : z ∈ diamPoints A) : b ∈ diamPoints A := by
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · by_contra hbF
    simp only at hunit
    have hw : -J (b - z) ≠ 0 := by
      intro h0
      have h1 := congrArg norm h0
      rw [norm_neg, norm_J, norm_zero, norm_eq_zero, sub_eq_zero] at h1
      exact hs.2.2.1 h1.symm
    obtain ⟨q, hq, hbq, hpos⟩ := Erdos99Lean.not_in_closed_half_plane h b (hX.1 hs.2.1) hbF _ hw
    have hqc : q ∈ core A := (Erdos99Lean.mem_core A q).2 ⟨hq, b, Erdos99Lean.core_subset A (hX.1 hs.2.1), by rw [dist_comm]; exact hbq⟩
    have hqz : dist q z ≤ 2 := by
      have h1 := dist_triangle q b z
      rw [dist_comm q b, dist_comm b z, hbq, hunit] at h1
      linarith
    have hqX := mem_of_near_corner h hX hr.nonneg hr.small hr.big hr.diam hr.inner hr.outer (nearRound_cell hX hr) hs.1 hzF hqc hqz
    have hl : 0 ≤ cross (b - z) (q - z) := hs.2.2.2 q hqX
    have h2 : inner ℝ (q - b) (-J (b - z)) = -cross (b - z) (q - z) := by
      simp only [inner_neg_J, cross, PiLp.sub_apply]
      ring
    rw [h2] at hpos
    linarith
  · exact hedge.2.1
theorem subset_diamPoints {z : R2d} (hz : z ∈ X) (hzF : z ∈ diamPoints A) : X ⊆ diamPoints A := by
  intro x hx
  obtain ⟨i, rfl⟩ := Erdos99Lean.polySucc_cycle hX.2.1 hX.three_le hz hx
  clear hx
  induction i with
  | zero => exact hzF
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact next_mem h hX hr (isSide_polySucc hX.2.1 hX.three_le (Erdos99Lean.polySucc_iterate_mem hX.2.1 hX.three_le hz i)) ih
variable (hXF : X ⊆ diamPoints A)
include hXF
omit h hr in
theorem three_le_F : 3 ≤ (diamPoints A).card := hX.three_le.trans (Finset.card_le_card hXF)
theorem nearRound_F : NearRound (diamPoints A) o R δ :=
  hr.nearRound (inConvexPosition_diamPoints h) (three_le_F hX hXF) (Erdos99Lean.diamPoints_subset A)
    (convexHull_mono (Finset.coe_subset.2 hXF))
theorem isSide_of_unit {a b : R2d} (ha : a ∈ diamPoints A) (hb : b ∈ diamPoints A) (hab : dist a b = 1)
    (ho : 0 ≤ cross (b - a) (o - a)) : IsSide (diamPoints A) a b := by
  have hne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    exact zero_ne_one hab
  refine ⟨ha, hb, hne, fun c hc => ?_⟩
  by_contra hneg
  have hneg' : cross (b - a) (c - a) < 0 := not_le.1 hneg
  have hsep := lex_sep h
  have hFA := Erdos99Lean.diamPoints_subset A
  have hca : c ≠ a := by
    rintro rfl
    rw [sub_self] at hneg'
    simp [cross] at hneg'
  have hcb : c ≠ b := by
    rintro rfl
    rw [cross_self] at hneg'
    exact lt_irrefl _ hneg'
  rcases (nearRound_F h hX hr hXF).cap (by linarith [hr.big]) ha hb hab ho (subset_convexHull ℝ _ (Finset.mem_coe.2 hc)) hneg' with h1 | h1
  · linarith [hsep c (hFA hc) a (hFA ha) hca]
  · linarith [hsep c (hFA hc) b (hFA hb) hcb]
theorem isSide_or_isSide {a b : R2d} (ha : a ∈ diamPoints A) (hb : b ∈ diamPoints A) (hab : dist a b = 1) :
    IsSide (diamPoints A) a b ∨ IsSide (diamPoints A) b a := by
  rcases le_total 0 (cross (b - a) (o - a)) with h1 | h1
  · exact Or.inl (isSide_of_unit h hX hr hXF ha hb hab h1)
  · refine Or.inr (isSide_of_unit h hX hr hXF hb ha (by rw [dist_comm]; exact hab) ?_)
    have h2 : cross (a - b) (o - b) = -cross (b - a) (o - a) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [h2]
    linarith
theorem side_of_side {a b : R2d} (hs : IsSide X a b) : IsSide (diamPoints A) a b := by
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · refine isSide_of_unit h hX hr hXF (hXF hs.1) (hXF hs.2.1) hunit (cross_nonneg_of_mem_hull hs ?_)
    exact hr.inner (Metric.mem_closedBall_self (by linarith [hr.small, hr.big, hr.nonneg]))
  · exact hedge
theorem eq_diamPoints : X = diamPoints A := by
  refine Finset.Subset.antisymm hXF fun c hc => ?_
  have h3 := hX.three_le
  have hcX : c ∈ convexHull ℝ (X : Set R2d) := by
    apply Erdos99Lean.mem_convexHull_of_depth_nonneg hX.2.1 h3
    intro a ha
    have h1 : 0 ≤ cross (polySucc X a - a) (c - a) := (side_of_side h hX hr hXF (isSide_polySucc hX.2.1 h3 ha)).2.2.2 c hc
    rw [Erdos99Lean.inner_rot_eq_det2]
    change 0 ≤ cross (Erdos99Lean.edgeDir X a) (c - a)
    unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
    rw [cross_smul_left]
    positivity
  have hext := inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hXF))
    ⟨hcX, inConvexPosition_diamPoints h c hc⟩
  exact Finset.mem_coe.1 (extremePoints_convexHull_subset hext)
theorem core_eq : core A = diamPoints A := by
  refine Finset.Subset.antisymm (fun y hy => ?_) (lex_diam_core h)
  have hXe := eq_diamPoints h hX hr hXF
  rw [← hXe]
  apply mem_of_mem_hull h hX hy
  rw [hXe, ← h.isNormalForm.convexHull_core_eq (lex_diam_core h)]
  exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
theorem dist_eq_one_of_isSide {a b : R2d} (hs : IsSide (diamPoints A) a b) : dist a b = 1 := by
  by_contra hne
  have hFc := inConvexPosition_diamPoints h
  have hN := nearRound_F h hX hr hXF
  have hcore := core_eq h hX hr hXF
  have hR := hr.big
  have haA := Erdos99Lean.diamPoints_subset A hs.1
  obtain ⟨-, q, hq, haq⟩ := (Erdos99Lean.mem_core A a).1 (hcore ▸ hs.1)
  have hpred : ∀ y ∈ A, dist a y = 1 → IsSide (diamPoints A) y a := by
    intro y hy hay
    have hyF : y ∈ diamPoints A := hcore ▸ (Erdos99Lean.mem_core A y).2 ⟨hy, a, haA, by rw [dist_comm]; exact hay⟩
    rcases isSide_or_isSide h hX hr hXF hs.1 hyF hay with h1 | h1
    · exact absurd (h1.succ_unique hFc hs ▸ hay) hne
    · exact h1
  have hqa := hpred q hq haq
  obtain ⟨ω, μ, ⟨hω, hμ, -, -, hω0, hμ0, heq⟩, hω1, hμ1⟩ := h.exists_isStrictStress_all
  have hsum : ∑ y ∈ A, ω a y • (a - y) = ω a q • (a - q) := by
    apply Finset.sum_eq_single_of_mem q hq
    intro y hy hyq
    rw [hω0 a haA y hy, zero_smul]
    intro hay
    exact hyq ((hpred y hy hay).pred_unique hFc hqa)
  have hst := heq a haA
  rw [hsum] at hst
  set r := dist a o with hrdef
  have hr1 : R - δ ≤ r := hN.le_dist_corner hs.1
  have hr2 : r ≤ R + δ := hr.outer a haA
  have hao : ‖a - o‖ = r := by rw [hrdef, dist_eq_norm]
  have hdir : |inner ℝ (a - o) (a - q)| ≤ R / 50 := by
    have h1 := hN.abs_inner_dir_le hqa (right_mem_segment ℝ q a)
    have h2 := dist_smul_sideDir hqa.2.2.1
    rw [dist_comm, haq, one_smul] at h2
    rw [h2] at h1
    have h3 : √(δ * R) ≤ R / 100 := by
      rw [Real.sqrt_le_left (by linarith)]
      have := mul_le_mul_of_nonneg_right hr.small (show 0 ≤ R by linarith)
      nlinarith
    linarith
  set ν : R2d := (a - o) - (R / 50) • (a - q) with hν
  have hqn : ‖a - q‖ = 1 := by rw [← dist_eq_norm]; exact haq
  have hleft : inner ℝ (ω a q • (a - q)) ν ≤ 0 := by
    rw [real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (hω a haA q hq) ?_
    rw [hν, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hqn, real_inner_comm]
    linarith [(abs_le.1 hdir).2]
  have hterm : ∀ y ∈ A, dist a y = Metric.diam (A : Set R2d) → 0 < inner ℝ (a - y) ν := by
    intro y hy hay
    obtain ⟨hs1, -⟩ := inner_partner_le hr.nonneg hr.small hR hr.diam hy hay haA hr1 hr2 (hr.outer y hy) (by rw [dist_self]; norm_num)
    have h1 : a - y = (2 : ℝ) • (a - o) - ((a - o) + (y - o)) := by module
    have h2 := (abs_le.1 (abs_real_inner_le_norm ((a - o) + (y - o)) (a - o))).2
    have h3 : ‖(a - o) + (y - o)‖ * ‖a - o‖ ≤ 3 / 100 * R * r :=
      mul_le_mul hs1 hao.le (norm_nonneg _) (by linarith)
    have h4 := (abs_le.1 (abs_real_inner_le_norm (a - y) (a - q))).2
    rw [hqn, mul_one, ← dist_eq_norm, hay, hr.diam] at h4
    have h5 : inner ℝ (a - y) (a - o) = 2 * r ^ 2 - inner ℝ ((a - o) + (y - o)) (a - o) := by
      conv_lhs => rw [h1]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hao]
    rw [hν, inner_sub_right, real_inner_smul_right, h5]
    have h6 : R / 50 * inner ℝ (a - y) (a - q) ≤ R / 50 * (2 * R) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h7 : 99 / 100 * R ≤ r := by linarith [hr.small, hr.nonneg]
    have h8 : 99 / 100 * R * (99 / 100 * R) ≤ r * r := mul_self_le_mul_self (by linarith) h7
    have h9 : R * r ≤ R * (101 / 100 * R) := mul_le_mul_of_nonneg_left (by linarith [hr.small, hr.nonneg]) (by linarith)
    nlinarith
  obtain ⟨-, y₀, hy₀, hay₀⟩ := (Erdos99Lean.mem_diamPoints A a).1 hs.1
  have hright : 0 < inner ℝ (∑ y ∈ A, μ a y • (a - y)) ν := by
    rw [sum_inner]
    refine Finset.sum_pos' (fun y hy => ?_) ⟨y₀, hy₀, ?_⟩
    · rw [real_inner_smul_left]
      by_cases hay : dist a y = Metric.diam (A : Set R2d)
      · exact mul_nonneg (hμ a haA y hy) (hterm y hy hay).le
      · rw [hμ0 a haA y hy hay, zero_mul]
    · rw [real_inner_smul_left]
      exact mul_pos (hμ1 a haA y₀ hy₀ hay₀) (hterm y₀ hy₀ hay₀)
  rw [← hst] at hright
  linarith
omit h hX hr hXF in
theorem mem_hullVertices (hD : 0 < Metric.diam (A : Set R2d)) {a : R2d} (ha : a ∈ diamPoints A) : a ∈ Erdos99.hullVertices A := by
  obtain ⟨haA, y, hy, hay⟩ := (Erdos99Lean.mem_diamPoints A a).1 ha
  exact Erdos99.mem_hullVertices_of_diam haA hy (dist_pos.1 (by rw [hay]; exact hD)) hay
theorem strict_left {a b p : R2d} (hs : IsSide (diamPoints A) a b) (hp : p ∈ A) (hpa : p ≠ a) (hpb : p ≠ b) :
    0 < cross (b - a) (p - a) := by
  have hR := hr.big
  have hD : 0 < Metric.diam (A : Set R2d) := by rw [hr.diam]; linarith
  have hab := dist_eq_one_of_isSide h hX hr hXF hs
  have ha := mem_hullVertices hD hs.1
  have hb := mem_hullVertices hD hs.2.1
  have hsep := lex_sep h
  have h1 := hsep p hp a (Erdos99Lean.diamPoints_subset A hs.1) hpa
  have h2 := hsep p hp b (Erdos99Lean.diamPoints_subset A hs.2.1) hpb
  have hFh : diamPoints A ⊆ Erdos99.hullVertices A := fun x hx => mem_hullVertices hD hx
  have hK := Erdos99.convexHull_hullVertices A
  have hpK : p ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with hneg | hzero
  · have hN : NearRound (Erdos99.hullVertices A) o R δ :=
      hr.nearRound (inConvexPosition_hullVertices A) ((three_le_F hX hXF).trans (Finset.card_le_card hFh))
        (Finset.filter_subset _ _) (convexHull_mono (Finset.coe_subset.2 (hXF.trans hFh)))
    have ho : 0 ≤ cross (b - a) (o - a) :=
      cross_nonneg_of_mem_hull hs (convexHull_mono (Finset.coe_subset.2 hXF)
        (hr.inner (Metric.mem_closedBall_self (by linarith [hr.small, hr.nonneg]))))
    rcases hN.cap (by linarith) ha hb hab ho (by rw [hK]; exact hpK) hneg with h3 | h3 <;> linarith
  ·
    set d := b - a with hd
    have hdn : d 0 ^ 2 + d 1 ^ 2 = 1 := by rw [← norm_sq_eq, hd, ← dist_eq_norm, dist_comm, hab, one_pow]
    set t := inner ℝ (p - a) d with ht
    have hpt : p - a = t • d := by
      have h3 : t = (p - a) 0 * d 0 + (p - a) 1 * d 1 := by rw [ht, inner_eq]
      unfold cross at hzero
      apply ext2
      · rw [PiLp.smul_apply, smul_eq_mul, h3]
        linear_combination (-(p - a) 0) * hdn - d 1 * hzero
      · rw [PiLp.smul_apply, smul_eq_mul, h3]
        linear_combination (-(p - a) 1) * hdn + d 0 * hzero
    have hdn' : ‖d‖ = 1 := by rw [hd, ← dist_eq_norm, dist_comm]; exact hab
    have hpb' : p - b = (t - 1) • d := by
      have h3 : p - b = (p - a) - d := by rw [hd]; abel
      rw [h3, hpt]
      module
    rw [dist_eq_norm, hpt, norm_smul, hdn', mul_one, Real.norm_eq_abs] at h1
    rw [dist_eq_norm, hpb', norm_smul, hdn', mul_one, Real.norm_eq_abs] at h2
    have haK : a ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 (Erdos99Lean.diamPoints_subset A hs.1))
    have hbK : b ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 (Erdos99Lean.diamPoints_subset A hs.2.1))
    have hpe : p = a + t • d := by rw [← hpt]; abel
    have hbe : b = a + d := by rw [hd]; abel
    have hcases : 2 ≤ t ∨ t ≤ -1 := by
      rcases le_abs.1 h1 with h3 | h3
      · rcases le_abs.1 h2 with h4 | h4
        · left; linarith
        · linarith
      · right; linarith
    rcases hcases with h3 | h3
    · have h4 : b ∈ openSegment ℝ a p := by
        refine ⟨1 - t⁻¹, t⁻¹, ?_, by positivity, by ring, ?_⟩
        · rw [sub_pos]
          exact inv_lt_one_of_one_lt₀ (by linarith)
        · rw [hpe, hbe, smul_add, smul_smul, inv_mul_cancel₀ (by linarith)]
          module
      exact hs.2.2.1 ((mem_extremePoints.1 (Erdos99.extreme_of_mem_hullVertices hb)).2 a haK p hpK h4).1
    · have ht1 : 0 < 1 - t := by linarith
      have h4 : a ∈ openSegment ℝ b p := by
        refine ⟨-t / (1 - t), 1 / (1 - t), div_pos (by linarith) ht1, by positivity, ?_, ?_⟩
        · field_simp
          ring
        · rw [hpe, hbe, smul_add, smul_add, smul_smul]
          have h5 : -t / (1 - t) + 1 / (1 - t) = 1 := by field_simp; ring
          have h6 : -t / (1 - t) + 1 / (1 - t) * t = 0 := by field_simp; ring
          calc (-t / (1 - t)) • a + (-t / (1 - t)) • d + ((1 / (1 - t)) • a + (1 / (1 - t) * t) • d)
              = (-t / (1 - t) + 1 / (1 - t)) • a + (-t / (1 - t) + 1 / (1 - t) * t) • d := by module
            _ = a := by rw [h5, h6, one_smul, zero_smul, add_zero]
      exact hs.2.2.1 ((mem_extremePoints.1 (Erdos99.extreme_of_mem_hullVertices ha)).2 b hbK p hpK h4).1.symm
end Lex
end E99Hoop.Close
end

section -- E99Hoop.SecOne.CellCut
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_iterate_mem IsLexMinimalOptimum core IsEdgeT edgesT
  mem_edgesT)
namespace E99Hoop.SecOne
theorem exists_unit_start {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1) :
    ∃ d ∈ X, ∀ i, i + 1 < X.card → dist ((polySucc X)^[i] d) ((polySucc X)^[i + 1] d) = 1 := by
  rcases (addedSides X).eq_empty_or_nonempty with h0 | ⟨⟨c, d⟩, hp⟩
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    refine ⟨d, hd, fun i _ => ?_⟩
    by_contra hne
    rw [Function.iterate_succ_apply'] at hne
    have h2 := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd i)
    have h4 : ((polySucc X)^[i] d, polySucc X ((polySucc X)^[i] d)) ∈ addedSides X := mem_addedSides.2 ⟨h2, hne⟩
    rw [h0] at h4
    exact Finset.notMem_empty _ h4
  · have hd : d ∈ X := (mem_addedSides.1 hp).1.2.1
    refine ⟨d, hd, fun i hi => ?_⟩
    by_contra hne
    rw [Function.iterate_succ_apply'] at hne
    have h2 := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd i)
    have h4 : ((polySucc X)^[i] d, polySucc X ((polySucc X)^[i] d)) ∈ addedSides X := mem_addedSides.2 ⟨h2, hne⟩
    have h5 := (Prod.ext_iff.1 (Finset.card_le_one.1 h1 _ h4 _ hp)).2
    simp only at h5
    have h6 : Function.IsPeriodicPt (polySucc X) (i + 1) d := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [Function.iterate_succ_apply']
      exact h5
    have h7 := h6.minimalPeriod_le (Nat.succ_pos i)
    rw [Erdos99Lean.polySucc_minimalPeriod hX h3 hd] at h7
    omega
theorem dist_corner_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1)
    {x y : R2d} (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ (X.card : ℝ) - 1 := by
  obtain ⟨d, hd, hstep⟩ := exists_unit_start hX h3 h1
  have hidx : ∀ z ∈ X, ∃ i, i < X.card ∧ (polySucc X)^[i] d = z := by
    intro z hz
    obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hX h3 hd hz
    refine ⟨i % X.card, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hi]
    conv_lhs => rw [← Erdos99Lean.polySucc_minimalPeriod hX h3 hd]
    exact Function.iterate_mod_minimalPeriod_eq
  have key : ∀ i j, i ≤ j → j < X.card → dist ((polySucc X)^[i] d) ((polySucc X)^[j] d) ≤ (X.card : ℝ) - 1 := by
    intro i j hij hj
    have h2 := dist_le_Ico_sum_of_dist_le (f := fun m => (polySucc X)^[m] d) hij (d := fun _ => (1 : ℝ))
      (fun {m} _ hm => (hstep m (by omega)).le)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h2
    have h4 : j - i + 1 ≤ X.card := by omega
    have h5 : ((j - i : ℕ) : ℝ) + 1 ≤ X.card := by exact_mod_cast h4
    exact h2.trans (by linarith)
  obtain ⟨i, hi, rfl⟩ := hidx x hx
  obtain ⟨j, hj, rfl⟩ := hidx y hy
  rcases le_total i j with hij | hij
  · exact key i j hij hj
  · rw [dist_comm]
    exact key j i hij hi
theorem dist_midpt_le_half (p q : R2d × R2d) : ‖midpt p - midpt q‖ ≤ 1 / 2 * (dist p.1 q.1 + dist p.2 q.2) := by
  have e : midpt p - midpt q = (1 / 2 : ℝ) • ((p.1 - q.1) + (p.2 - q.2)) := by
    unfold midpt
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
theorem dist_midpt_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1)
    {p q : R2d × R2d} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) : ‖midpt p - midpt q‖ ≤ (X.card : ℝ) - 1 := by
  have hp' := mem_ccwSides.1 hp
  have hq' := mem_ccwSides.1 hq
  have h2 := dist_midpt_le_half p q
  have h4 := dist_corner_le hX h3 h1 hp'.1 hq'.1
  have h5 := dist_corner_le hX h3 h1 hp'.2.1 hq'.2.1
  linarith
theorem tentLip_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tentLip δ := by
  unfold tentLip
  positivity
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem IsCell.dist_corner_le_card {X : Finset R2d} (hX : IsCell A X) {x y : R2d} (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ X.card := by
  have := dist_corner_le hX.2.1 hX.three_le (IsCell.card_added_le_one h hX) hx hy
  linarith
theorem IsCell.dist_midpt_le_card {X : Finset R2d} (hX : IsCell A X) {p q : R2d × R2d} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) :
    ‖midpt p - midpt q‖ ≤ X.card := by
  have := dist_midpt_le hX.2.1 hX.three_le (IsCell.card_added_le_one h hX) hp hq
  linarith
theorem abs_sum_sign_le_wt {X : Finset R2d} (hX : IsCell A X) {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p))| ≤ (wt X : ℝ) := by
  rcases wt_cases h hX with ⟨h0, h4, hw⟩ | ⟨-, h3, hw⟩
  · have hunit : ∀ a b, IsSide X a b → dist a b = 1 := by
      intro a b hs
      by_contra hd
      have h1 : (a, b) ∈ addedSides X := mem_addedSides.2 ⟨hs, hd⟩
      rw [h0] at h1
      exact Finset.notMem_empty _ h1
    have hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c := by
      intro a b c h1 h2
      have ha := Erdos99Lean.core_subset A (hX.1 h1.1)
      have hb := Erdos99Lean.core_subset A (hX.1 h1.2.1)
      have hc := Erdos99Lean.core_subset A (hX.1 h2.2.1)
      have hac : a ≠ c := by
        rintro rfl
        exact Erdos99Lean.not_isSide_both hX.2.1 hX.three_le h1 h2
      refine lt_of_le_of_ne (lex_sep h a ha c hc hac) fun he => ?_
      exact h.1.2.1 ⟨a, ha, b, hb, c, hc, hunit _ _ h1, hunit _ _ h2, he.symm⟩
    have h1 := abs_sum_real_sign_le_sub_four hX.2.1 h4 hunit hdiag hξ
    rw [hw]
    push_cast
    exact h1
  · have h1 := abs_sum_real_sign_le_sub_two hX.2.1 h3 hξ
    rw [hw]
    push_cast
    exact h1
omit h in
theorem isCell_of_exc {X : Finset R2d} (hX : X ∈ excCells A) : IsCell A X := mem_cells.1 (Finset.mem_filter.1 hX).1
theorem share_nonneg {X : Finset R2d} (hX : IsCell A X) : 0 ≤ share X := by
  have h1 : (0 : ℝ) ≤ wt X := by exact_mod_cast wt_nonneg h hX
  exact div_nonneg h1 (Nat.cast_nonneg _)
theorem rimW_nonneg {δ : ℝ} (hT : TentFacts δ) (o : R2d) (R : ℝ) (j : ℕ) : 0 ≤ rimW A o R δ j :=
  Finset.sum_nonneg fun _ hX => Finset.sum_nonneg fun _ _ => mul_nonneg (share_nonneg h (isCell_of_exc hX)) (hT.tent_nonneg _ _)
theorem innerW_nonneg {δ : ℝ} (hT : TentFacts δ) (o : R2d) (R : ℝ) : 0 ≤ innerW A o R δ :=
  Finset.sum_nonneg fun _ hX => Finset.sum_nonneg fun _ _ => mul_nonneg (share_nonneg h (isCell_of_exc hX)) (hT.coreTent_nonneg _)
omit h in
theorem sum_rimW_add_innerW {δ : ℝ} (hT : TentFacts δ) {o : R2d} {R : ℝ}
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ = ((∑ X ∈ excCells A, wt X : ℤ) : ℝ) := by
  unfold rimW innerW
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun X hX => ?_
  have hc := isCell_of_exc hX
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have h1 : ∀ p ∈ ccwSides X, ∑ j ∈ Finset.range (rimM δ), share X * tent δ j (place o R p) + share X * coreTent δ (place o R p) =
      share X := by
    intro p hp
    have hp' := mem_ccwSides.1 hp
    rw [← Finset.mul_sum, ← mul_add, add_comm, hT.sum_eq _ (hplace p (hc.1 hp'.1) (hc.1 hp'.2.1)), mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_ccwSides hc.2.1 hc.three_le, nsmul_eq_mul]
  have h3 : (X.card : ℝ) ≠ 0 := by
    have := hc.three_le
    exact_mod_cast (by omega : X.card ≠ 0)
  unfold share
  field_simp
theorem sum_wt_exc_le (hn : 3 ≤ n) : ((∑ X ∈ excCells A, wt X : ℤ) : ℝ) ≤ (edgesT A).card := by
  have h1 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h1
  exact_mod_cast h1
theorem sum_rimW_add_innerW_le (hn : 3 ≤ n) {δ : ℝ} (hT : TentFacts δ) {o : R2d} {R : ℝ}
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ ≤ (edgesT A).card := by
  rw [sum_rimW_add_innerW hT hplace]
  exact sum_wt_exc_le h hn
theorem abs_tent_sub_le {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : R2d} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) {X : Finset R2d} (hX : IsCell A X) (j : ℕ)
    {p q : R2d × R2d} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) :
    |tent δ j (place o R p) - tent δ j (place o R q)| ≤ tentLip δ * X.card / R := by
  have hp' := mem_ccwSides.1 hp
  have hq' := mem_ccwSides.1 hq
  have h1 := hT.lip j _ _ (hplace p (hX.1 hp'.1) (hX.1 hp'.2.1)) (hplace q (hX.1 hq'.1) (hX.1 hq'.2.1))
  have e : place o R p - place o R q = R⁻¹ • (midpt p - midpt q) := by
    unfold place
    module
  have h2 : ‖place o R p - place o R q‖ ≤ X.card / R := by
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (IsCell.dist_midpt_le_card h hX hp hq) (inv_nonneg.2 hR.le)
  calc _ ≤ _ := h1
    _ ≤ tentLip δ * (X.card / R) := mul_le_mul_of_nonneg_left h2 (tentLip_nonneg hδ)
    _ = _ := by ring
omit h in
theorem abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
theorem cell_cut {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : R2d} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) {X : Finset R2d} (hX : X ∈ excCells A)
    {L : ℕ} (hL : 4 < L) (j : ℕ) {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, cutFun o R δ j ξ p| ≤
      ((L : ℝ) / (L - 4)) * ∑ p ∈ ccwSides X, share X * tent δ j (place o R p) + 6 * tentLip δ * L / R * wt X := by
  have hc := isCell_of_exc hX
  have hL' : (4 : ℝ) < L := by exact_mod_cast hL
  have hk3 := hc.three_le
  have hk0 : (0 : ℝ) < X.card := by exact_mod_cast (by omega : 0 < X.card)
  have hw1 : (1 : ℝ) ≤ wt X := by exact_mod_cast one_le_wt h hX
  have hlip := tentLip_nonneg hδ
  set g : R2d × R2d → ℝ := fun p => tent δ j (place o R p) with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => hT.tent_nonneg _ _
  have hS0 : 0 ≤ ∑ p ∈ ccwSides X, g p := Finset.sum_nonneg fun p _ => hg0 p
  have hsh : ∑ p ∈ ccwSides X, share X * g p = share X * ∑ p ∈ ccwSides X, g p := (Finset.mul_sum _ _ _).symm
  have hcut : ∑ p ∈ ccwSides X, cutFun o R δ j ξ p = ∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p)) := rfl
  have hE0 : 0 ≤ 6 * tentLip δ * L / R * wt X := by positivity
  change _ ≤ (L : ℝ) / (L - 4) * ∑ p ∈ ccwSides X, share X * g p + _
  rw [hcut, hsh]
  have hcard : (ccwSides X).card = X.card := card_ccwSides hc.2.1 hc.three_le
  rcases le_or_gt X.card L with hkL | hkL
  ·
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 (by omega : 0 < (ccwSides X).card)
    have hkL' : (X.card : ℝ) ≤ L := by exact_mod_cast hkL
    have hnear : ∀ p ∈ ccwSides X, ∀ q ∈ ccwSides X, |g p - g q| ≤ tentLip δ * L / R := by
      intro p hp q hq
      refine (abs_tent_sub_le h hT hδ hR hplace hc j hp hq).trans ?_
      gcongr
    set lam : ℝ := tentLip δ * L / R with hlam
    have hlam0 : 0 ≤ lam := by positivity
    have h5 : (X.card : ℝ) ≤ 5 * wt X := by exact_mod_cast card_le_five_wt h hc (Finset.mem_filter.1 hX).2
    have e1 : ∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p)) =
        g p₀ * ∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p)) +
          ∑ p ∈ ccwSides X, (g p - g p₀) * Real.sign (cross ξ (edir p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have b1 : |g p₀ * ∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p))| ≤ g p₀ * wt X := by
      rw [abs_mul, abs_of_nonneg (hg0 p₀)]
      exact mul_le_mul_of_nonneg_left (abs_sum_sign_le_wt h hc hξ) (hg0 p₀)
    have b2 : |∑ p ∈ ccwSides X, (g p - g p₀) * Real.sign (cross ξ (edir p))| ≤ X.card * lam := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ p ∈ ccwSides X, |(g p - g p₀) * Real.sign (cross ξ (edir p))| ≤ lam := by
        intro p hp
        rw [abs_mul]
        calc _ ≤ lam * 1 := mul_le_mul (hnear p hp p₀ hp₀) (abs_real_sign_le_one _) (abs_nonneg _) hlam0
          _ = lam := mul_one _
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
      rw [hcard, nsmul_eq_mul]
    have b3 : X.card * g p₀ ≤ ∑ p ∈ ccwSides X, g p + X.card * lam := by
      have h6 : ∑ p ∈ ccwSides X, g p₀ ≤ ∑ p ∈ ccwSides X, (g p + lam) :=
        Finset.sum_le_sum fun p hp => by linarith [(abs_le.1 (hnear p₀ hp₀ p hp)).2]
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul] at h6
    have b4 : g p₀ * wt X ≤ share X * ∑ p ∈ ccwSides X, g p + wt X * lam := by
      have h7 := mul_le_mul_of_nonneg_left b3 (share_nonneg h hc)
      have h8 : share X * X.card = wt X := div_mul_cancel₀ _ hk0.ne'
      calc g p₀ * wt X = share X * (X.card * g p₀) := by rw [← h8]; ring
        _ ≤ share X * (∑ p ∈ ccwSides X, g p + X.card * lam) := h7
        _ = share X * ∑ p ∈ ccwSides X, g p + (share X * X.card) * lam := by ring
        _ = _ := by rw [h8]
    have b5 : share X * ∑ p ∈ ccwSides X, g p ≤ (L : ℝ) / (L - 4) * (share X * ∑ p ∈ ccwSides X, g p) := by
      refine le_mul_of_one_le_left (mul_nonneg (share_nonneg h hc) hS0) ?_
      rw [one_le_div (by linarith)]
      linarith
    have b6 : (X.card : ℝ) * lam ≤ 5 * wt X * lam := mul_le_mul_of_nonneg_right h5 hlam0
    have e2 : 6 * tentLip δ * L / R * wt X = 5 * wt X * lam + wt X * lam := by
      rw [hlam]
      ring
    rw [e1, e2]
    refine (abs_add_le _ _).trans ?_
    linarith
  ·
    have hkL' : (L : ℝ) < X.card := by exact_mod_cast hkL
    have b1 : |∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p))| ≤ ∑ p ∈ ccwSides X, g p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_of_nonneg (hg0 p)]
      exact mul_le_of_le_one_right (hg0 p) (abs_real_sign_le_one _)
    have hw4 : (X.card : ℝ) - 4 ≤ wt X := by
      rcases wt_cases h hc with ⟨-, -, hw⟩ | ⟨-, -, hw⟩ <;> rw [hw] <;> push_cast <;> linarith
    have b2 : 1 ≤ (L : ℝ) / (L - 4) * share X := by
      unfold share
      rw [div_mul_div_comm, one_le_div (mul_pos (by linarith) hk0)]
      nlinarith
    have b3 : ∑ p ∈ ccwSides X, g p ≤ (L : ℝ) / (L - 4) * (share X * ∑ p ∈ ccwSides X, g p) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hS0 b2
    linarith
theorem sum_cells_cut (hn : 3 ≤ n) {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : R2d} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4)
    {L : ℕ} (hL : 4 < L) (j : ℕ) {ξ : R2d} (hξ : ξ ≠ 0) :
    |∑ X ∈ excCells A, ∑ p ∈ ccwSides X, cutFun o R δ j ξ p| ≤
      ((L : ℝ) / (L - 4)) * rimW A o R δ j + 6 * tentLip δ * L / R * (edgesT A).card := by
  have hlip := tentLip_nonneg hδ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun X hX => cell_cut h hT hδ hR hplace hX hL j hξ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_wt_exc_le h hn
  push_cast at h1
  have h2 : 6 * tentLip δ * L / R * ∑ X ∈ excCells A, (wt X : ℝ) ≤ 6 * tentLip δ * L / R * (edgesT A).card :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold rimW
  linarith
end Lex
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.RimSides
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)
namespace E99Hoop.SecOne
noncomputable section
variable {n : ℕ} {A : Finset R2d} {o : R2d} {δ κ c : ℝ} {p : R2d × R2d}
theorem norm_place {R : ℝ} (hR : 0 < R) (o : R2d) (p : R2d × R2d) : ‖place o R p‖ = dist (midpt p) o / R := by
  unfold place
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, dist_eq_norm, inv_mul_eq_div]
theorem dist_midpt_centre_le (p : R2d × R2d) (y : R2d) : dist (midpt p) y ≤ (dist p.1 y + dist p.2 y) / 2 := by
  have h : midpt p - y = (1 / 2 : ℝ) • ((p.1 - y) + (p.2 - y)) := by
    unfold midpt
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm, dist_eq_norm]
  have := norm_add_le (p.1 - y) (p.2 - y)
  linarith
theorem dist_fst_midpt (p : R2d × R2d) : dist p.1 (midpt p) = dist p.1 p.2 / 2 := by
  have h : p.1 - midpt p = (1 / 2 : ℝ) • (p.1 - p.2) := by
    unfold midpt
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm]
  ring
theorem midpt_mem_segment (p : R2d × R2d) : midpt p ∈ segment ℝ p.1 p.2 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by unfold midpt; module⟩
theorem place_le (hD : 0 < Metric.diam (A : Set R2d)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (h1 : p.1 ∈ A) (h2 : p.2 ∈ A) : ‖place o (Metric.diam (A : Set R2d) / 2) p‖ ≤ 1 + δ / 4 := by
  rw [norm_place (half_pos hD), div_le_iff₀ (half_pos hD)]
  have h := dist_midpt_centre_le p o
  have a := hr.ball _ h1
  have b := hr.ball _ h2
  have k : κ * Metric.diam (A : Set R2d) ≤ δ / 100 * Metric.diam (A : Set R2d) := mul_le_mul_of_nonneg_right hκ hD.le
  have := mul_pos hδ hD
  nlinarith
theorem place_le_core (hD : 0 < Metric.diam (A : Set R2d)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (h1 : p.1 ∈ core A) (h2 : p.2 ∈ core A) : ‖place o (Metric.diam (A : Set R2d) / 2) p‖ ≤ 1 + δ / 4 :=
  place_le hD hκ hδ hr (Erdos99Lean.core_subset A h1) (Erdos99Lean.core_subset A h2)
theorem place_le_edgesT (hD : 0 < Metric.diam (A : Set R2d)) (hκ : κ ≤ δ / 100) (hδ : 0 < δ) (hr : RimRound A o κ c)
    (hp : p ∈ edgesT A) : ‖place o (Metric.diam (A : Set R2d) / 2) p‖ ≤ 1 + δ / 4 :=
  have h := mem_edgesT.1 hp
  place_le hD hκ hδ hr (Finset.mem_filter.1 h.1).1 (Finset.mem_filter.1 h.2.1).1
theorem le_place_sharp (hD : 0 < Metric.diam (A : Set R2d)) (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100)
    (hr : RimRound A o κ c) (hp : p ∈ edgesT A) (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) :
    1 - 3 * δ / 100 ≤ ‖place o (Metric.diam (A : Set R2d) / 2) p‖ := by
  rw [norm_place (half_pos hD), le_div_iff₀ (half_pos hD)]
  have a := (hr.corner _ (mem_edgesT.1 hp).1).1
  have t := dist_triangle p.1 (midpt p) o
  rw [dist_fst_midpt] at t
  have k : κ * Metric.diam (A : Set R2d) ≤ δ / 100 * Metric.diam (A : Set R2d) := mul_le_mul_of_nonneg_right hκ hD.le
  have l : c * Metric.diam (A : Set R2d) ≤ δ / 100 * Metric.diam (A : Set R2d) := mul_le_mul_of_nonneg_right hc hD.le
  nlinarith
theorem le_place (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100)
    (hr : RimRound A o κ c) (hp : p ∈ edgesT A) (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) :
    1 - δ / 4 ≤ ‖place o (Metric.diam (A : Set R2d) / 2) p‖ := by
  have := le_place_sharp hD hκ hc hr hp hs
  linarith
theorem sideDir_near (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set R2d) / 2) p) ≠ 0) : ‖sideDir p.1 p.2 - rimTan δ j‖ ≤ 2 * δ := by
  have h1 := hr.dir _ _ (mem_edgesT.1 hp) hs _ (midpt_mem_segment p)
  have h2 := hT.supp j _ hj
  have h3 := le_place_sharp hD hκ hc hr hp hs
  have h4 : ‖place o (Metric.diam (A : Set R2d) / 2) p‖ ≤ 1 + δ / 4 := place_le_edgesT hD hκ hδ hr hp
  have hR : (0 : ℝ) < (Metric.diam (A : Set R2d) / 2)⁻¹ := inv_pos.2 (half_pos hD)
  have h5 : ‖midpt p - o‖⁻¹ • (midpt p - o) = ‖place o (Metric.diam (A : Set R2d) / 2) p‖⁻¹ •
      place o (Metric.diam (A : Set R2d) / 2) p := by
    unfold place
    rw [norm_smul, Real.norm_of_nonneg hR.le, smul_smul, mul_inv]
    congr 1
    field_simp
  rw [h5] at h1
  set y := place o (Metric.diam (A : Set R2d) / 2) p with hy
  have hy0 : 0 < ‖y‖ := by linarith
  have h6 : ‖‖y‖⁻¹ • y - y‖ ≤ δ / 4 := by
    have e1 : ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y := by module
    have e2 : ‖(‖y‖⁻¹ - 1) • y‖ = |1 - ‖y‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      conv_lhs => rw [← abs_of_pos hy0, ← abs_mul]
      rw [abs_of_pos hy0, sub_mul, inv_mul_cancel₀ hy0.ne', one_mul]
    rw [e1, e2, abs_le]
    constructor <;> linarith
  have h7 : sideDir p.1 p.2 - rimTan δ j =
      (sideDir p.1 p.2 - J (‖y‖⁻¹ • y)) + J (‖y‖⁻¹ • y - y) + J (y - rimPt δ j) := by
    unfold rimTan
    rw [J_sub, J_sub]
    abel
  rw [h7]
  have h8 := norm_add₃_le (a := sideDir p.1 p.2 - J (‖y‖⁻¹ • y)) (b := J (‖y‖⁻¹ • y - y)) (c := J (y - rimPt δ j))
  rw [norm_J, norm_J] at h8
  linarith
theorem sign_pos_mul {d x : ℝ} (hd : 0 < d) : Real.sign (d * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hd h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hd h)]
theorem sign_cross_edir (ξ : R2d) (h : p.1 ≠ p.2) :
    Real.sign (cross ξ (edir p)) = Real.sign (cross ξ (sideDir p.1 p.2)) := by
  unfold edir
  rw [← dist_smul_sideDir h, cross_smul_right, sign_pos_mul (dist_pos.2 h)]
theorem sign_cutPos_side (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set R2d) / 2) p) ≠ 0) : Real.sign (cross (cutPos δ j) (edir p)) = -1 := by
  have hne := (mem_edgesT.1 hp).2.2.1
  rw [sign_cross_edir _ hne]
  exact hT.sign_pos_near j _ (norm_sideDir hne) (sideDir_near hT hD hδ hδ1 hκ hc hr hp hs hj)
theorem sign_cutNeg_side (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (hp : p ∈ edgesT A)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set R2d) / 2) p) ≠ 0) : Real.sign (cross (cutNeg δ j) (edir p)) = 1 := by
  have hne := (mem_edgesT.1 hp).2.2.1
  rw [sign_cross_edir _ hne]
  exact hT.sign_neg_near j _ (norm_sideDir hne) (sideDir_near hT hD hδ hδ1 hκ hc hr hp hs hj)
theorem abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
theorem abs_sum_edgesT_le (hT : TentFacts δ) {R : ℝ} {j : ℕ} {ξ : R2d} {σ : ℝ} (hσ : |σ| ≤ 1)
    (h : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d) → tent δ j (place o R p) ≠ 0 →
      Real.sign (cross ξ (edir p)) = -σ) :
    |∑ p ∈ edgesT A, cutFun o R δ j ξ p + σ * rimF A o R δ j| ≤ 2 * rimLong A o R δ c j := by
  unfold rimF rimLong
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have ht := hT.tent_nonneg j (place o R p)
  have e : cutFun o R δ j ξ p + σ * tent δ j (place o R p) =
      tent δ j (place o R p) * (Real.sign (cross ξ (edir p)) + σ) := by
    unfold cutFun
    ring
  rw [e]
  split_ifs with hl
  · rw [abs_mul, abs_of_nonneg ht, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ht
    have := abs_add_le (Real.sign (cross ξ (edir p))) σ
    have := abs_sign_le (cross ξ (edir p))
    linarith
  · by_cases h0 : tent δ j (place o R p) = 0
    · rw [h0, zero_mul, abs_zero]
    · rw [h p hp (not_lt.1 hl) h0, neg_add_cancel, mul_zero, abs_zero]
theorem sum_edgesT_cutPos (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    |∑ p ∈ edgesT A, cutFun o (Metric.diam (A : Set R2d) / 2) δ j (cutPos δ j) p +
      rimF A o (Metric.diam (A : Set R2d) / 2) δ j| ≤ 2 * rimLong A o (Metric.diam (A : Set R2d) / 2) δ c j := by
  have h := abs_sum_edgesT_le (A := A) (o := o) (c := c) hT (R := Metric.diam (A : Set R2d) / 2) (j := j)
    (ξ := cutPos δ j) (σ := 1) (by norm_num)
    (fun p hp hs h0 => sign_cutPos_side hT hD hδ hδ1 hκ hc hr hp hs h0)
  rwa [one_mul] at h
theorem sum_edgesT_cutNeg (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    |∑ p ∈ edgesT A, cutFun o (Metric.diam (A : Set R2d) / 2) δ j (cutNeg δ j) p -
      rimF A o (Metric.diam (A : Set R2d) / 2) δ j| ≤ 2 * rimLong A o (Metric.diam (A : Set R2d) / 2) δ c j := by
  have h := abs_sum_edgesT_le (A := A) (o := o) (c := c) hT (R := Metric.diam (A : Set R2d) / 2) (j := j)
    (ξ := cutNeg δ j) (σ := -1) (by norm_num)
    (fun p hp hs h0 => by rw [neg_neg]; exact sign_cutNeg_side hT hD hδ hδ1 hκ hc hr hp hs h0)
  rwa [neg_one_mul, ← sub_eq_add_neg] at h
theorem rimF_nonneg (hT : TentFacts δ) (A : Finset R2d) (o : R2d) (R : ℝ) (j : ℕ) : 0 ≤ rimF A o R δ j :=
  Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _
theorem rimLong_nonneg (hT : TentFacts δ) (A : Finset R2d) (o : R2d) (R c : ℝ) (j : ℕ) : 0 ≤ rimLong A o R δ c j :=
  Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _
theorem card_long_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hc0 : 0 < c) :
    (((edgesT A).filter (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2)).card : ℝ) ≤ Real.pi / c :=
  card_long_sides_le h hn hc0
theorem sum_rimF_ge (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d))
    (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) :
    ((edgesT A).card : ℝ) - Real.pi / c ≤
      ∑ j ∈ Finset.range (rimM δ), rimF A o (Metric.diam (A : Set R2d) / 2) δ j := by
  have h1 := card_long_le h hn hc0
  have h2 : ((edgesT A).card : ℝ) - (((edgesT A).filter
      (fun p => c * Metric.diam (A : Set R2d) < dist p.1 p.2)).card : ℝ) =
      ∑ p ∈ edgesT A, (1 - if c * Metric.diam (A : Set R2d) < dist p.1 p.2 then (1 : ℝ) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ p ∈ edgesT A, (1 - if c * Metric.diam (A : Set R2d) < dist p.1 p.2 then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (rimM δ), rimF A o (Metric.diam (A : Set R2d) / 2) δ j := by
    unfold rimF
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => ?_
    split_ifs with hl
    · rw [sub_self]
      exact Finset.sum_nonneg fun _ _ => hT.tent_nonneg _ _
    · have a := hT.sum_eq _ (place_le_edgesT hD hκ hδ hr hp)
      have b := hT.core_zero _ (le_place hD hδ hκ hc hr hp (not_lt.1 hl))
      linarith
  linarith
theorem sum_rimLong_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ)
    (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hr : RimRound A o κ c) :
    ∑ j ∈ Finset.range (rimM δ), rimLong A o (Metric.diam (A : Set R2d) / 2) δ c j ≤ Real.pi / c := by
  refine le_trans ?_ (card_long_le h hn hc0)
  unfold rimLong
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have a := hT.sum_eq _ (place_le_edgesT hD hκ hδ hr (Finset.mem_filter.1 hp).1)
  have b := hT.coreTent_nonneg (place o (Metric.diam (A : Set R2d) / 2) p)
  rw [Nat.cast_one]
  linarith
theorem rimM_pos (hδ : 0 < δ) : 0 < rimM δ := Nat.ceil_pos.2 (by positivity)
theorem rimPt_mod (hδ : 0 < δ) (j : ℕ) : rimPt δ (j % rimM δ) = rimPt δ j := by
  have hM : (rimM δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (rimM_pos hδ).ne'
  have h : (j : ℝ) = rimM δ * ((j / rimM δ : ℕ) : ℝ) + ((j % rimM δ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j (rimM δ)).symm
  have e1 : 2 * Real.pi * j / rimM δ =
      2 * Real.pi * ((j % rimM δ : ℕ) : ℝ) / rimM δ + (((j / rimM δ : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h, Int.cast_natCast]
    field_simp
    ring
  unfold rimPt
  rw [e1, e_add_int_two_pi]
theorem tent_mod (hδ : 0 < δ) (j : ℕ) (y : R2d) : tent δ (j % rimM δ) y = tent δ j y := by
  unfold tent rimBump
  rw [rimPt_mod hδ]
theorem tent_le_one (hT : TentFacts δ) (hδ : 0 < δ) (j : ℕ) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) : tent δ j y ≤ 1 := by
  rw [← tent_mod hδ]
  have a := hT.sum_eq y hy
  have b := hT.coreTent_nonneg y
  have d := Finset.single_le_sum (f := fun i => tent δ i y) (fun i _ => hT.tent_nonneg i y)
    (Finset.mem_range.2 (Nat.mod_lt j (rimM_pos hδ)))
  linarith
theorem dist_fst_place (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d)) (hδ : 0 < δ) (hc : c ≤ δ / 100)
    (hs : dist p.1 p.2 ≤ c * Metric.diam (A : Set R2d)) {j : ℕ}
    (hj : tent δ j (place o (Metric.diam (A : Set R2d) / 2) p) ≠ 0) :
    dist p.1 (o + (Metric.diam (A : Set R2d) / 2) • rimPt δ j) ≤ 2 * δ * Metric.diam (A : Set R2d) := by
  have h2 := hT.supp j _ hj
  have hR := half_pos hD
  have e1 : midpt p - (o + (Metric.diam (A : Set R2d) / 2) • rimPt δ j) =
      (Metric.diam (A : Set R2d) / 2) • (place o (Metric.diam (A : Set R2d) / 2) p - rimPt δ j) := by
    unfold place
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have t := dist_triangle p.1 (midpt p) (o + (Metric.diam (A : Set R2d) / 2) • rimPt δ j)
  rw [dist_fst_midpt, dist_eq_norm (midpt p), e1, norm_smul, Real.norm_of_nonneg hR.le] at t
  have a := mul_le_mul_of_nonneg_left h2.le hR.le
  have b : c * Metric.diam (A : Set R2d) ≤ δ / 100 * Metric.diam (A : Set R2d) := mul_le_mul_of_nonneg_right hc hD.le
  have := mul_pos hδ hD
  nlinarith
theorem rimF_le (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) (hT : TentFacts δ) (hD : 0 < Metric.diam (A : Set R2d))
    (hδ : 0 < δ) (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) (hr : RimRound A o κ c) (j : ℕ) :
    rimF A o (Metric.diam (A : Set R2d) / 2) δ j ≤ 13 * δ * Metric.diam (A : Set R2d) + 1 + Real.pi / c := by
  have h1 := card_long_le h hn hc0
  have hs0 : 0 ≤ 2 * δ * Metric.diam (A : Set R2d) := by positivity
  have h2 : (((edgesT A).filter (fun p => dist p.1 (o + (Metric.diam (A : Set R2d) / 2) • rimPt δ j) ≤
      2 * δ * Metric.diam (A : Set R2d))).card : ℝ) ≤ 2 * Real.pi * (2 * δ * Metric.diam (A : Set R2d)) + 1 :=
    card_sides_diam_ball_le h _ hs0
  have h3 : rimF A o (Metric.diam (A : Set R2d) / 2) δ j ≤
      ∑ p ∈ edgesT A, ((if dist p.1 (o + (Metric.diam (A : Set R2d) / 2) • rimPt δ j) ≤
        2 * δ * Metric.diam (A : Set R2d) then (1 : ℝ) else 0) +
        if c * Metric.diam (A : Set R2d) < dist p.1 p.2 then (1 : ℝ) else 0) := by
    unfold rimF
    refine Finset.sum_le_sum fun p hp => ?_
    have a := tent_le_one hT hδ j (place_le_edgesT hD hκ hδ hr hp)
    by_cases hl : c * Metric.diam (A : Set R2d) < dist p.1 p.2
    · rw [if_pos hl]
      split_ifs <;> linarith
    · by_cases h0 : tent δ j (place o (Metric.diam (A : Set R2d) / 2) p) = 0
      · rw [h0]
        split_ifs <;> norm_num
      · rw [if_pos (dist_fst_place hT hD hδ hc (not_lt.1 hl) h0), if_neg hl]
        linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h3
  have h4 := Real.pi_lt_d2
  have := mul_pos hδ hD
  nlinarith
end
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.SatAlgebra
open scoped Classical
namespace E99Hoop.SecOne
theorem le_of_two_cuts {F₁ F₂ X₁ X₂ S₁ S₂ b m W E l : ℝ} (e1 : F₁ = X₁ + S₁) (e2 : F₂ = X₂ + S₂)
    (h1 : |F₁ + b| ≤ 2 * l) (h2 : |F₂ - b| ≤ 2 * l) (h3 : |X₁| ≤ W) (h4 : |X₂| ≤ W) (h5 : |S₁ - m| ≤ E) (h6 : |S₂ - m| ≤ E) :
    b + |m| ≤ W + E + 2 * l := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  have a5 := abs_le.1 h5
  have a6 := abs_le.1 h6
  rcases abs_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
theorem sat_algebra {M : ℕ} {b w m E l : ℕ → ℝ} {Bad : Finset ℕ} (hBad : Bad ⊆ Finset.range M) {q I θ lam Lc B : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hb : ∀ j, 0 ≤ b j) (hE : ∀ j, 0 ≤ E j) (hl : ∀ j, 0 ≤ l j) (hI : 0 ≤ I) (hθ : 1 ≤ θ) (hlam : 0 ≤ lam)
    (h1 : ∀ j ∈ Finset.range M, j ∉ Bad → b j + |m j| ≤ θ * w j + lam + E j + 2 * l j)
    (h2 : q - Lc ≤ ∑ j ∈ Finset.range M, b j) (h3 : ∑ j ∈ Finset.range M, w j + I ≤ q)
    (h4 : ∑ j ∈ Finset.range M, l j ≤ Lc) (h5 : ∑ j ∈ Bad, b j ≤ B) :
    (∑ j ∈ Finset.range M \ Bad, |m j| ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B) ∧
    (I ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B) ∧
    (∑ j ∈ Finset.range M, |b j - w j| ≤ 2 * ((θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B)) := by
  set G := Finset.range M \ Bad with hG
  have split : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range M, f j = ∑ j ∈ G, f j + ∑ j ∈ Bad, f j :=
    fun f => (Finset.sum_sdiff hBad).symm
  have mono : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∑ j ∈ G, f j ≤ ∑ j ∈ Finset.range M, f j :=
    fun f hf => Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ => hf j
  have hcard : (G.card : ℝ) * lam ≤ M * lam := by
    refine mul_le_mul_of_nonneg_right ?_ hlam
    have := Finset.card_le_card (Finset.sdiff_subset : G ⊆ Finset.range M)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hsumG : ∑ j ∈ G, (b j + |m j|) ≤ ∑ j ∈ G, (θ * w j + lam + E j + 2 * l j) :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsumG
  have gE := mono E hE
  have gl := mono l hl
  have gw := mono w hw
  have g0 : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → 0 ≤ ∑ j ∈ s, f j := fun s f hf => Finset.sum_nonneg fun j _ => hf j
  have hm0 := g0 G (fun j => |m j|) (fun j => abs_nonneg _)
  have hw0 := g0 G w hw
  have hb' := split b
  have hq0 : 0 ≤ q := by linarith [g0 (Finset.range M) w hw]
  have hθw : θ * ∑ j ∈ G, w j ≤ θ * (q - I) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hθI : I ≤ θ * I := by nlinarith
  have key : ∑ j ∈ G, |m j| + θ * I ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 3 * Lc + B := by
    have : θ * (q - I) = (θ - 1) * q + q - θ * I := by ring
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hpos : ∑ j ∈ Finset.range M, max (b j - w j) 0 ≤ (θ - 1) * q + M * lam + ∑ j ∈ Finset.range M, E j + 2 * Lc + B := by
    rw [split]
    have p1 : ∑ j ∈ Bad, max (b j - w j) 0 ≤ ∑ j ∈ Bad, b j :=
      Finset.sum_le_sum fun j _ => max_le (by linarith [hw j]) (hb j)
    have p2 : ∑ j ∈ G, max (b j - w j) 0 ≤ ∑ j ∈ G, ((θ - 1) * w j + lam + E j + 2 * l j) := by
      refine Finset.sum_le_sum fun j hj => max_le ?_ ?_
      · have := h1 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
        linarith [abs_nonneg (m j)]
      · have := mul_nonneg (sub_nonneg.2 hθ) (hw j)
        linarith [hE j, hl j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at p2
    have p3 : (θ - 1) * ∑ j ∈ G, w j ≤ (θ - 1) * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have habs : ∀ j, |b j - w j| = 2 * max (b j - w j) 0 - (b j - w j) := by
    intro j
    rcases le_total 0 (b j - w j) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hsum : ∑ j ∈ Finset.range M, |b j - w j| =
      2 * ∑ j ∈ Finset.range M, max (b j - w j) 0 - (∑ j ∈ Finset.range M, b j - ∑ j ∈ Finset.range M, w j) := by
    rw [Finset.sum_congr rfl fun j _ => habs j, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hLc : 0 ≤ Lc := (g0 (Finset.range M) l hl).trans h4
  rw [hsum]
  linarith
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.StripCut
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
namespace E99Hoop.SecOne
noncomputable section
def tentStep (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) (p : R2d × R2d) : ℝ :=
  |tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))|
theorem tentStep_nonneg (A : Finset R2d) (o : R2d) (R δ : ℝ) (j : ℕ) (p : R2d × R2d) : 0 ≤ tentStep A o R δ j p := abs_nonneg _
theorem edir_hopEnd (X : Finset R2d) (p : R2d × R2d) : edir (hopEnd X p) = edir p := hopEnd_sub p
theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
theorem abs_stripCut_sub_rimNet_le {A : Finset R2d} {o : R2d} {R δ : ℝ} {j : ℕ} {ξ : R2d} {S : Finset (R2d × R2d)}
    (hS : S ⊆ strips A)
    (hs : ∀ p ∈ strips A, p ∉ S → Real.sign (cross ξ (edir p)) = Real.sign (cross (rimTan δ j) (edir p))) :
    |stripCut A o R δ j ξ - rimNet A o R δ j| ≤ ∑ p ∈ S, tentStep A o R δ j p := by
  have e : stripCut A o R δ j ξ - rimNet A o R δ j = 1 / 2 * ∑ p ∈ strips A,
      (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) := by
    unfold stripCut rimNet cutFun
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [edir_hopEnd]
    ring
  have e2 : ∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) =
      ∑ p ∈ S, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) := by
    refine (Finset.sum_subset hS fun p hp hpS => ?_).symm
    rw [hs p hp hpS, sub_self, mul_zero]
  rw [e, e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∑ p ∈ S, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p)))| ≤
      ∑ p ∈ S, 2 * tentStep A o R δ j p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    linarith [abs_sign_le_one (cross ξ (edir p)), abs_sign_le_one (cross (rimTan δ j) (edir p))]
  rw [← Finset.mul_sum] at h1
  linarith
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem card_filter_strips {𝒯 : Finset (Finset (Sym2 R2d))} (h𝒯 : 𝒯 ⊆ Erdos99.tracks (core A)) :
    ((strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯)).card = 2 * 𝒯.card := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hmaps : ∀ p ∈ (strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯),
      Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯 := fun p hp => (Finset.mem_filter.1 hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have h2 : ∀ T ∈ 𝒯, (((strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯)).filter
      (fun p => Erdos99.trackOf (core A) s(p.1, p.2) = T)).card = 2 := by
    intro T hT
    refine Eq.trans (congrArg Finset.card ?_) (card_strips_of_mem_tracks hS ht (h𝒯 hT))
    ext p
    simp only [Finset.mem_filter, mem_strips]
    constructor
    · rintro ⟨⟨h3, -⟩, h4⟩
      exact ⟨h3.mem, h3, (h3.stripEdges_eq hS ht).trans h4⟩
    · rintro ⟨-, h3, h4⟩
      have h5 := (h3.stripEdges_eq hS ht).symm.trans h4
      exact ⟨⟨h3, h5 ▸ hT⟩, h5⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
theorem two_mul_card_tracks_le : 2 * (Erdos99.tracks (core A)).card ≤ (strips A).card := by
  rw [← card_filter_strips h (Finset.Subset.refl _)]
  exact Finset.card_le_card (Finset.filter_subset _ _)
theorem card_tracks_le (hn : 3 ≤ n) : (Erdos99.tracks (core A)).card ≤ 3 * (edgesT A).card := by
  have h1 := two_mul_card_tracks_le h
  have h2 := card_strips_le h hn
  omega
theorem norm_mids_sub_le (p : R2d × R2d) : ∀ k ≤ hopLen (core A) p, ‖mids (core A) p k - mids (core A) p 0‖ ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := (mids_step (lex_sepCore h) (lex_triCore h) (show k < hopLen (core A) p by omega)).1
    have h2 := norm_add_le (mids (core A) p (k + 1) - mids (core A) p k) (mids (core A) p k - mids (core A) p 0)
    rw [sub_add_sub_cancel, h1] at h2
    have h3 := ih (by omega)
    push_cast
    linarith
theorem norm_place_sub_le {o : R2d} {R : ℝ} (hR : 0 < R) {p : R2d × R2d} (hp : IsStrip (core A) p) :
    ‖place o R p - place o R (hopEnd (core A) p)‖ ≤ hopLen (core A) p / R := by
  have h1 := norm_mids_sub_le h p _ le_rfl
  unfold mids at h1
  rw [hp.dart_hopLen, dart_zero, norm_sub_rev] at h1
  have e : place o R p - place o R (hopEnd (core A) p) = R⁻¹ • (midpt p - midpt (hopEnd (core A) p)) := by
    unfold place
    module
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)
omit h in
theorem hopEnd_mem_core {p : R2d × R2d} (hp : IsStrip (core A) p) :
    (hopEnd (core A) p).1 ∈ core A ∧ (hopEnd (core A) p).2 ∈ core A := by
  have h1 := dart_mem hp.mem (hopLen (core A) p)
  rw [hp.dart_hopLen] at h1
  exact Finset.mem_product.1 h1
variable {o : R2d} {R δ : ℝ} (hT : TentFacts δ)
  (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4)
include hT hplace
omit h in
theorem sum_tentStep_le_two {p : R2d × R2d} (hp : IsStrip (core A) p) :
    ∑ j ∈ Finset.range (rimM δ), tentStep A o R δ j p ≤ 2 := by
  have key : ∀ q : R2d × R2d, q.1 ∈ core A → q.2 ∈ core A → ∑ j ∈ Finset.range (rimM δ), tent δ j (place o R q) ≤ 1 := by
    intro q h1 h2
    have h3 := hT.sum_eq _ (hplace q h1 h2)
    linarith [hT.coreTent_nonneg (place o R q)]
  have h1 := Finset.mem_product.1 hp.mem
  have h2 := hopEnd_mem_core hp
  have h3 : ∑ j ∈ Finset.range (rimM δ), tentStep A o R δ j p ≤
      ∑ j ∈ Finset.range (rimM δ), (tent δ j (place o R p) + tent δ j (place o R (hopEnd (core A) p))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := hT.tent_nonneg j (place o R p)
    have h5 := hT.tent_nonneg j (place o R (hopEnd (core A) p))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [Finset.sum_add_distrib] at h3
  linarith [key p h1.1 h1.2, key _ h2.1 h2.2]
theorem tentStep_le (hR : 0 < R) (hδ : 0 < δ) (j : ℕ) {p : R2d × R2d} (hp : IsStrip (core A) p) :
    tentStep A o R δ j p ≤ tentLip δ * (hopLen (core A) p / R) := by
  have h1 := Finset.mem_product.1 hp.mem
  have h2 := hopEnd_mem_core hp
  have h3 : 0 ≤ tentLip δ := by unfold tentLip; positivity
  exact (hT.lip j _ _ (hplace p h1.1 h1.2) (hplace _ h2.1 h2.2)).trans
    (mul_le_mul_of_nonneg_left (norm_place_sub_le h hR hp) h3)
end Lex
theorem strips_cut {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {D : ℝ}
    (hDA : D = Metric.diam (A : Set R2d)) (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ) (hT : TentFacts δ) {o : R2d}
    (hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o (D / 2) p‖ ≤ 1 + δ / 4)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * (c₂ * D) ≤ 20000 * (Erdos99.tracks (core A)).card ∧
      ∃ E : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧
        ∑ j ∈ Finset.range (rimM δ), E j ≤ 12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) +
          4 * ((Erdos99.tracks (core A)).filter (fun T => c₁ * D ≤ Erdos99.trackLength (core A) T ∧
            (Erdos99.trackLength (core A) T : ℝ) < c₂ * D)).card + 163840 / (δ * c₂) ∧
        ∀ j ∈ Finset.range (rimM δ), j ∉ Bad →
          |stripCut A o (D / 2) δ j (cutPos δ j) - rimNet A o (D / 2) δ j| ≤ E j ∧
          |stripCut A o (D / 2) δ j (cutNeg δ j) - rimNet A o (D / 2) δ j| ≤ E j := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hR : 0 < D / 2 := by positivity
  have hL : 0 ≤ tentLip δ := by unfold tentLip; positivity
  obtain ⟨Disc, hDisc, Cs, hCs, hD1, hD2, hD3⟩ :=
    track_clustering_core h (E99Hoop.SecOne.card_core_le h hn) hδ (mul_pos hc₂ hD)
  rw [← hDA] at hD1
  set tr : R2d × R2d → Finset (Sym2 R2d) := fun p => Erdos99.trackOf (core A) s(p.1, p.2) with htr
  set 𝒯 := (Erdos99.tracks (core A)).filter (fun T => c₁ * D ≤ Erdos99.trackLength (core A) T ∧
            (Erdos99.trackLength (core A) T : ℝ) < c₂ * D) with h𝒯
  set P : ℂ → Finset ℕ := fun c => (Finset.range (rimM δ)).filter
    (fun j => ∃ u : R2d, ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ) with hP
  set few := (strips A).filter (fun p => (hopLen (core A) p : ℝ) < c₂ * D ∨ tr p ∈ Disc) with hfew
  have hlen : ∀ p ∈ strips A, Erdos99.trackLength (core A) (tr p) = hopLen (core A) p :=
    fun p hp => (mem_strips.1 hp).trackLength_trackOf hS ht
  refine ⟨Cs.biUnion P, ?_, ?_, fun j => ∑ p ∈ few, tentStep A o (D / 2) δ j p,
    fun j => Finset.sum_nonneg fun p _ => tentStep_nonneg _ _ _ _ _ _, ?_, ?_⟩
  · exact Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _
  ·
    have h1 : ((Cs.biUnion P).card : ℝ) ≤ Cs.card * 10000 := by
      have h2 : ((Cs.biUnion P).card : ℝ) ≤ ∑ c ∈ Cs, ((P c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h2.trans ((Finset.sum_le_sum fun c hc => hT.crit c (hCs c hc)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos hc₂ hD).le
    linarith
  ·
    rw [Finset.sum_comm]
    set K : ℝ := rimM δ * (tentLip δ * (2 * c₁)) with hK
    have hK0 : 0 ≤ K := by positivity
    have h1 : ∀ p ∈ few, ∑ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤
        K + if tr p ∈ 𝒯 ∪ Disc then 2 else 0 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hps := mem_strips.1 hp1
      by_cases hs : (hopLen (core A) p : ℝ) < c₁ * D
      · have h2 : ∀ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤ tentLip δ * (2 * c₁) := by
          intro j _
          refine (tentStep_le h hT hplace hR hδ j hps).trans (mul_le_mul_of_nonneg_left ?_ hL)
          rw [div_le_iff₀ hR]
          linarith
        have h3 := Finset.sum_le_sum h2
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
        have h4 : (0 : ℝ) ≤ if tr p ∈ 𝒯 ∪ Disc then 2 else 0 := by split_ifs <;> norm_num
        linarith
      · have h2 : tr p ∈ 𝒯 ∪ Disc := by
          rcases hp2 with h3 | h3
          · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hps.trackOf_mem, ?_, ?_⟩)
            · rw [hlen p hp1]; exact not_lt.1 hs
            · rw [hlen p hp1]; exact h3
          · exact Finset.mem_union_right _ h3
        rw [if_pos h2]
        linarith [sum_tentStep_le_two hT hplace hps]
    have h2 : ∑ p ∈ few, ∑ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤
        ∑ p ∈ strips A, (K + if tr p ∈ 𝒯 ∪ Disc then 2 else 0) := by
      refine (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
      intro p _ _
      split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_strips h (Finset.union_subset (Finset.filter_subset _ _) hDisc)] at h2
    have h3 : ((strips A).card : ℝ) ≤ 6 * (edgesT A).card := by exact_mod_cast card_strips_le h hn
    have h4 := mul_le_mul_of_nonneg_right h3 hK0
    have h5 : ((𝒯 ∪ Disc).card : ℝ) ≤ 𝒯.card + Disc.card := by exact_mod_cast Finset.card_union_le _ _
    have h6 : (Disc.card : ℝ) ≤ 40960 / (δ * c₂) := by
      rw [le_div_iff₀ (mul_pos hδ hc₂)]
      refine le_of_mul_le_mul_right ?_ hD
      linarith
    have h7 : (163840 : ℝ) / (δ * c₂) = 4 * (40960 / (δ * c₂)) := by ring
    have h8 : 6 * ((edgesT A).card : ℝ) * K = 12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) := by
      rw [hK]; ring
    push_cast at h2
    rw [h7, ← h8]
    linarith
  ·
    intro j hj hjB
    have key : ∀ p ∈ strips A, p ∉ few → ‖edir p‖ = 1 ∧ 8 * δ < |cross (rimTan δ j) (edir p)| := by
      intro p hp hpf
      have hps := mem_strips.1 hp
      have hu : ‖edir p‖ = 1 := hps.norm_dir hS ht
      refine ⟨hu, ?_⟩
      have h1 : ¬ ((hopLen (core A) p : ℝ) < c₂ * D ∨ tr p ∈ Disc) := fun h2 => hpf (Finset.mem_filter.2 ⟨hp, h2⟩)
      rw [not_or, not_lt] at h1
      obtain ⟨c, hcC, hcd⟩ := hD3 (tr p) hps.trackOf_mem h1.2 (by rw [hlen p hp]; exact h1.1)
      have hself : s(p.1, p.2) ∈ tr p := by
        obtain ⟨q, hq⟩ := hps.2
        exact Erdos99.mem_trackOf_self hq.rhombusEdge
      have e : Erdos99.tdir (tr p) = Erdos99.dir6 (edir p) := by
        rw [Erdos99.tdir_eq hps.trackOf_mem hself, Erdos99.dir6_dv_mk, ← Erdos99.dir6_neg, neg_sub]
        rfl
      rw [e] at hcd
      by_contra hle
      exact hjB (Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_filter.2 ⟨hj, edir p, hu, hcd, not_lt.1 hle⟩⟩)
    constructor
    · exact abs_stripCut_sub_rimNet_le (Finset.filter_subset _ _) fun p hp hpf =>
        hT.sign_pos_far j _ (key p hp hpf).1 (key p hp hpf).2
    · exact abs_stripCut_sub_rimNet_le (Finset.filter_subset _ _) fun p hp hpf =>
        hT.sign_neg_far j _ (key p hp hpf).1 (key p hp hpf).2
end
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.Tents
open scoped EuclideanGeometry
open scoped Classical
namespace E99Hoop.SecOne
noncomputable section
theorem tf_norm_e_sub_sq (a b : ℝ) : ‖e a - e b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  ring
theorem tf_norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [tf_norm_e_sub_sq, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]
theorem tf_abs_le_of_norm {a b : ℝ} (h : |a - b| ≤ Real.pi) : |a - b| ≤ Real.pi / 2 * ‖e a - e b‖ := by
  have hp := Real.pi_pos
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := Real.cos_le_one_sub_mul_cos_sq h
  rw [sq_abs, mul_pow, tf_norm_e_sub_sq]
  have h2 : Real.pi ^ 2 * (2 / Real.pi ^ 2 * (a - b) ^ 2) = 2 * (a - b) ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]
theorem tf_M_ge {δ : ℝ} : 32 / δ ≤ (rimM δ : ℝ) := Nat.le_ceil _
theorem tf_M_pos {δ : ℝ} (h0 : 0 < δ) : 0 < (rimM δ : ℝ) := lt_of_lt_of_le (by positivity) tf_M_ge
theorem tf_M_mul_ge {δ : ℝ} (h0 : 0 < δ) : 32 ≤ (rimM δ : ℝ) * δ := (div_le_iff₀ h0).1 tf_M_ge
theorem tf_M_mul_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) : (rimM δ : ℝ) * δ ≤ 33 := by
  have h2 : (rimM δ : ℝ) < 32 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 32 / δ * δ = 32 := by field_simp
  nlinarith
theorem tf_norm_rimPt (δ : ℝ) (j : ℕ) : ‖rimPt δ j‖ = 1 := norm_e _
theorem tf_rimPt_mod {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : rimPt δ j = rimPt δ (j % rimM δ) := by
  have hM := (tf_M_pos h0).ne'
  unfold rimPt
  have h : (j : ℝ) = (rimM δ : ℝ) * ((j / rimM δ : ℕ) : ℝ) + ((j % rimM δ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j (rimM δ)).symm
  rw [← e_add_int_two_pi (2 * Real.pi * ((j % rimM δ : ℕ) : ℝ) / rimM δ) ((j / rimM δ : ℕ) : ℤ)]
  congr 1
  rw [Int.cast_natCast]
  conv_lhs => rw [h]
  field_simp
  ring
theorem tf_cover {δ : ℝ} (h0 : 0 < δ) {v : R2d} (hv : ‖v‖ = 1) : ∃ j ∈ Finset.range (rimM δ), ‖v - rimPt δ j‖ ≤ δ / 5 := by
  have hp := Real.pi_pos
  have hM := tf_M_pos h0
  obtain ⟨α, ha0, ha1, hva⟩ : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧ v = e α := by
    obtain ⟨α, ⟨h2, h3⟩, h4⟩ := exists_e_eq hv
    rcases lt_or_ge α 0 with h | h
    · exact ⟨α + 2 * Real.pi, by linarith, by linarith, by rw [e_add_two_pi, h4]⟩
    · exact ⟨α, h, by linarith, h4⟩
  have hx0 : 0 ≤ α * rimM δ / (2 * Real.pi) := by positivity
  refine ⟨⌊α * rimM δ / (2 * Real.pi)⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.floor_lt hx0, div_lt_iff₀ (by positivity)]
    nlinarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one (α * rimM δ / (2 * Real.pi))
    set j : ℕ := ⌊α * rimM δ / (2 * Real.pi)⌋₊
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [hva]
    refine (tf_norm_e_sub_le _ _).trans ?_
    have h3 : α - 2 * Real.pi * j / rimM δ = (α * rimM δ - j * (2 * Real.pi)) / rimM δ := by
      field_simp
    rw [h3, abs_of_nonneg (div_nonneg (by linarith) hM.le), div_le_iff₀ hM]
    have h4 := tf_M_mul_ge h0
    have h5 := Real.pi_lt_d2
    nlinarith
theorem tf_rimBump_nonneg (δ : ℝ) (j : ℕ) (y : R2d) : 0 ≤ rimBump δ j y := le_max_left _ _
theorem tf_coreBump_nonneg (δ : ℝ) (y : R2d) : 0 ≤ coreBump δ y := le_max_left _ _
theorem tf_bumpSum_nonneg (δ : ℝ) (y : R2d) : 0 ≤ bumpSum δ y := add_nonneg (tf_coreBump_nonneg δ y) (Finset.sum_nonneg fun j _ => tf_rimBump_nonneg δ j y)
theorem tf_rimBump_le {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (y : R2d) : rimBump δ j y ≤ bumpSum δ y := by
  have hM : 0 < rimM δ := by exact_mod_cast tf_M_pos h0
  have h1 : rimBump δ j y = rimBump δ (j % rimM δ) y := by
    unfold rimBump
    rw [tf_rimPt_mod h0 j]
  rw [h1]
  have h2 := Finset.single_le_sum (f := fun i => rimBump δ i y) (fun i _ => tf_rimBump_nonneg δ i y)
    (Finset.mem_range.2 (Nat.mod_lt j hM))
  have h3 := tf_coreBump_nonneg δ y
  unfold bumpSum
  linarith
theorem tf_coreBump_le (δ : ℝ) (y : R2d) : coreBump δ y ≤ bumpSum δ y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => tf_rimBump_nonneg δ j y)
theorem tf_bumpSum_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) {y : R2d} (hy : ‖y‖ ≤ 1 + δ / 4) : δ / 4 ≤ bumpSum δ y := by
  rcases le_or_gt ‖y‖ (1 - δ / 2) with h | h
  · refine le_trans ?_ (tf_coreBump_le δ y)
    refine le_trans ?_ (le_max_right _ _)
    linarith
  · have hpos : 0 < ‖y‖ := by linarith
    have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨j, -, hj⟩ := tf_cover h0 hv
    refine le_trans ?_ (tf_rimBump_le h0 j y)
    refine le_trans ?_ (le_max_right _ _)
    have h2 : ‖y - ‖y‖⁻¹ • y‖ ≤ δ / 2 := by
      have h3 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [h3, norm_smul, Real.norm_eq_abs, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, one_mul,
        inv_mul_cancel₀ hpos.ne', abs_le]
      constructor <;> linarith
    have h4 := norm_sub_le_norm_sub_add_norm_sub y (‖y‖⁻¹ • y) (rimPt δ j)
    linarith
theorem tf_abs_max_sub (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have := abs_max_sub_max_le_abs a b 0
  rwa [max_comm a, max_comm b] at this
theorem tf_rimBump_lip (δ : ℝ) (j : ℕ) (y y' : R2d) : |rimBump δ j y - rimBump δ j y'| ≤ ‖y - y'‖ := by
  refine (tf_abs_max_sub _ _).trans ?_
  have h := abs_norm_sub_norm_le (y' - rimPt δ j) (y - rimPt δ j)
  rw [sub_sub_sub_cancel_right, norm_sub_rev y' y] at h
  rwa [sub_sub_sub_cancel_left]
theorem tf_coreBump_lip (δ : ℝ) (y y' : R2d) : |coreBump δ y - coreBump δ y'| ≤ ‖y - y'‖ := by
  refine (tf_abs_max_sub _ _).trans ?_
  have h := abs_norm_sub_norm_le y' y
  rw [norm_sub_rev y' y] at h
  rwa [sub_sub_sub_cancel_left]
theorem tf_bumpSum_lip (δ : ℝ) (y y' : R2d) : |bumpSum δ y - bumpSum δ y'| ≤ (rimM δ + 1) * ‖y - y'‖ := by
  have h1 : bumpSum δ y - bumpSum δ y' = (coreBump δ y - coreBump δ y') +
      ∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y') := by
    unfold bumpSum
    rw [Finset.sum_sub_distrib]
    ring
  have h2 : |∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y')| ≤ rimM δ * ‖y - y'‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖y - y'‖ fun j _ => tf_rimBump_lip δ j y y').trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
  rw [h1]
  have h3 := abs_add_le (coreBump δ y - coreBump δ y') (∑ j ∈ Finset.range (rimM δ), (rimBump δ j y - rimBump δ j y'))
  have h4 := tf_coreBump_lip δ y y'
  linarith
theorem tf_tent_nonneg (δ : ℝ) (j : ℕ) (y : R2d) : 0 ≤ tent δ j y :=
  div_nonneg (tf_rimBump_nonneg δ j y) (tf_bumpSum_nonneg δ y)
theorem tf_coreTent_nonneg (δ : ℝ) (y : R2d) : 0 ≤ coreTent δ y :=
  div_nonneg (tf_coreBump_nonneg δ y) (tf_bumpSum_nonneg δ y)
theorem tf_sum_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (y : R2d) (hy : ‖y‖ ≤ 1 + δ / 4) :
    coreTent δ y + ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1 := by
  have h2 : 0 < bumpSum δ y := lt_of_lt_of_le (by positivity) (tf_bumpSum_ge h0 h1 hy)
  unfold coreTent tent
  rw [← Finset.sum_div, ← add_div]
  exact div_self h2.ne'
theorem tf_core_zero (δ : ℝ) (y : R2d) (hy : 1 - δ / 4 ≤ ‖y‖) : coreTent δ y = 0 := by
  have h : coreBump δ y = 0 := max_eq_left (by linarith)
  unfold coreTent
  rw [h, zero_div]
theorem tf_core_one {δ : ℝ} (h0 : 0 < δ) (y : R2d) (hy : ‖y‖ ≤ 1 - δ) : coreTent δ y = 1 := by
  have h1 : ∑ j ∈ Finset.range (rimM δ), rimBump δ j y = 0 := by
    refine Finset.sum_eq_zero fun j _ => max_eq_left ?_
    have h2 := norm_sub_norm_le (rimPt δ j) y
    rw [norm_sub_rev, tf_norm_rimPt] at h2
    linarith
  have h3 : 0 < coreBump δ y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  unfold coreTent bumpSum
  rw [h1, add_zero]
  exact div_self h3.ne'
theorem tf_lip {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (y y' : R2d) (hy : ‖y‖ ≤ 1 + δ / 4)
    (hy' : ‖y'‖ ≤ 1 + δ / 4) : |tent δ j y - tent δ j y'| ≤ tentLip δ * ‖y - y'‖ := by
  have hS := tf_bumpSum_ge h0 h1 hy
  have hS' := tf_bumpSum_ge h0 h1 hy'
  have hd : 0 < δ / 4 := by positivity
  have hSp : 0 < bumpSum δ y := lt_of_lt_of_le hd hS
  have hSp' : 0 < bumpSum δ y' := lt_of_lt_of_le hd hS'
  have h2 := tf_rimBump_lip δ j y y'
  have h3 := tf_bumpSum_lip δ y y'
  have ht0 : 0 ≤ tent δ j y' := tf_tent_nonneg δ j y'
  have ht1 : tent δ j y' ≤ 1 := (div_le_one hSp').2 (tf_rimBump_le h0 j y')
  have h4 : tent δ j y - tent δ j y' =
      ((rimBump δ j y - rimBump δ j y') - tent δ j y' * (bumpSum δ y - bumpSum δ y')) / bumpSum δ y := by
    unfold tent
    field_simp
    ring
  have h5 : |(rimBump δ j y - rimBump δ j y') - tent δ j y' * (bumpSum δ y - bumpSum δ y')| ≤ (rimM δ + 2) * ‖y - y'‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_of_le_one_left (abs_nonneg (bumpSum δ y - bumpSum δ y')) ht1
    linarith
  have h6 : tentLip δ * ‖y - y'‖ = (rimM δ + 2) * ‖y - y'‖ / (δ / 4) := by
    unfold tentLip
    field_simp
  rw [h4, abs_div, abs_of_pos hSp, h6]
  exact div_le_div₀ (by positivity) h5 hd hS
theorem tf_supp (δ : ℝ) (j : ℕ) (y : R2d) (h : tent δ j y ≠ 0) : ‖y - rimPt δ j‖ < δ := by
  by_contra h1
  apply h
  have h2 : rimBump δ j y = 0 := max_eq_left (by linarith)
  unfold tent
  rw [h2, zero_div]
theorem tf_card_interval (S : Finset ℕ) {a r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ S, |(j : ℝ) - a| ≤ r) : (S.card : ℝ) ≤ 2 * r + 1 := by
  have h1 : S.card ≤ (Finset.Icc ⌈a - r⌉ ⌊a + r⌋).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) (fun j hj => ?_) (fun i _ j _ hij => Int.ofNat.inj hij)
    have h2 := abs_le.1 (h j hj)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · exact Int.ceil_le.2 (by push_cast; linarith)
    · exact Int.le_floor.2 (by push_cast; linarith)
  rw [Int.card_Icc] at h1
  have h3 : (S.card : ℝ) ≤ (((⌊a + r⌋ + 1 - ⌈a - r⌉).toNat : ℕ) : ℝ) := by exact_mod_cast h1
  refine h3.trans ?_
  rcases le_total 0 (⌊a + r⌋ + 1 - ⌈a - r⌉) with hz | hz
  · have h4 : (((⌊a + r⌋ + 1 - ⌈a - r⌉).toNat : ℕ) : ℝ) = ((⌊a + r⌋ + 1 - ⌈a - r⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz
    rw [h4]
    push_cast
    linarith [Int.floor_le (a + r), Int.le_ceil (a - r)]
  · rw [Int.toNat_of_nonpos hz, Nat.cast_zero]
    linarith
theorem tf_count {δ : ℝ} (h0 : 0 < δ) {m : ℕ} (hm : 0 < m) {v : R2d} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    (((Finset.range (rimM δ)).filter (fun j : ℕ => ‖e (m * (2 * Real.pi * j / rimM δ)) - v‖ ≤ s)).card : ℝ) ≤
      (m + 1) * (s * rimM δ / (2 * m) + 1) := by
  have hp := Real.pi_pos
  have hM := tf_M_pos h0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨α, ⟨ha0, ha1⟩, hva⟩ := exists_e_eq hv
  set S := (Finset.range (rimM δ)).filter (fun j : ℕ => ‖e (m * (2 * Real.pi * j / rimM δ)) - v‖ ≤ s) with hS
  let T : ℕ → Finset ℕ := fun k => S.filter (fun j =>
    |(j : ℝ) - (α + k * (2 * Real.pi)) * rimM δ / (2 * Real.pi * m)| ≤ s * rimM δ / (4 * m))
  have hsub : S ⊆ (Finset.range (m + 1)).biUnion T := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hjM : (j : ℝ) + 1 ≤ rimM δ := by exact_mod_cast Finset.mem_range.1 hj1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set a : ℝ := m * (2 * Real.pi * j / rimM δ) with ha
    have ha2 : 0 ≤ a := by positivity
    have ha3 : a < 2 * Real.pi * m := by
      have : a = 2 * Real.pi * m * (j / rimM δ) := by rw [ha]; ring
      rw [this]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hM).2 (by linarith))
    set x : ℝ := (a - α) / (2 * Real.pi) + 1 / 2 with hx
    have hx1 : x * (2 * Real.pi) = a - α + Real.pi := by rw [hx]; field_simp
    have hx0 : 0 ≤ x := by
      by_contra hcon
      nlinarith
    have hxm : x < m + 1 := by
      by_contra hcon
      nlinarith
    have hk0 := Nat.floor_le hx0
    have hk1 := Nat.lt_floor_add_one x
    have hk2 : ⌊x⌋₊ < m + 1 := (Nat.floor_lt hx0).2 (by push_cast; exact hxm)
    set k : ℕ := ⌊x⌋₊
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk2, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
    have h1 : |a - (α + k * (2 * Real.pi))| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : e (α + k * (2 * Real.pi)) = v := by
      rw [hva]
      exact_mod_cast e_add_int_two_pi α (k : ℤ)
    have h3 := tf_abs_le_of_norm h1
    rw [h2] at h3
    have h4 : |a - (α + k * (2 * Real.pi))| ≤ Real.pi / 2 * s := h3.trans (by gcongr)
    have h5 : (j : ℝ) - (α + k * (2 * Real.pi)) * rimM δ / (2 * Real.pi * m) =
        (a - (α + k * (2 * Real.pi))) * (rimM δ / (2 * Real.pi * m)) := by
      rw [ha]
      field_simp
    have h6 : 0 < (rimM δ : ℝ) / (2 * Real.pi * m) := by positivity
    rw [h5, abs_mul, abs_of_pos h6]
    refine (mul_le_mul_of_nonneg_right h4 h6.le).trans (le_of_eq ?_)
    field_simp
    ring
  have hT : ∀ k ∈ Finset.range (m + 1), ((T k).card : ℝ) ≤ s * rimM δ / (2 * m) + 1 := by
    intro k _
    refine (tf_card_interval (T k) (r := s * rimM δ / (4 * m)) (by positivity) fun j hj => (Finset.mem_filter.1 hj).2).trans
      (le_of_eq ?_)
    field_simp
    ring
  have h7 : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), ((T k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h7.trans ((Finset.sum_le_card_nsmul _ _ _ hT).trans (le_of_eq ?_))
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring
theorem tf_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (v : R2d) (hv : ‖v‖ = 1) (s : ℝ) (hs : 0 ≤ s) :
    (((Finset.range (rimM δ)).filter (fun j => ‖rimPt δ j - v‖ ≤ s)).card : ℝ) ≤ 40 * s / δ + 4 := by
  have h2 := tf_count h0 one_pos hv hs
  simp only [Nat.cast_one, one_mul] at h2
  refine h2.trans ?_
  have h3 : (rimM δ : ℝ) ≤ 33 / δ := (le_div_iff₀ h0).2 (tf_M_mul_le h0 h1)
  have h4 : s * rimM δ ≤ s * (33 / δ) := mul_le_mul_of_nonneg_left h3 hs
  have h5 : 40 * s / δ = s * (33 / δ) + 7 * (s / δ) := by ring
  have h6 : 0 ≤ s / δ := by positivity
  rw [h5]
  linarith
theorem tf_toC_e (a : ℝ) : Erdos99.toC (e a) = Complex.exp (a * Complex.I) := by
  have h : Erdos99.toC (e a) = ((e a) 0 : ℂ) + ((e a) 1 : ℂ) * Complex.I :=
    Complex.orthonormalBasisOneI_repr_symm_apply (e a)
  rw [h, Complex.exp_mul_I, e_zero_coord, e_one_coord, Complex.ofReal_cos, Complex.ofReal_sin]
theorem tf_dir6_e (a : ℝ) : Erdos99.dir6 (e a) = Erdos99.toC (e (6 * a)) := by
  rw [Erdos99.dir6_of_norm_eq_one (norm_e a), tf_toC_e, tf_toC_e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem tf_six_close (a b : ℝ) : ‖e (6 * a) - e (6 * b)‖ ≤ 6 * |Real.sin (a - b)| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [tf_norm_e_sub_sq, mul_pow, sq_abs]
  have h1 : 6 * a - 6 * b = 2 * (3 * (a - b)) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_sq', Real.sin_three_mul]
  set t := Real.sin (a - b)
  have ht : t ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have ht0 := sq_nonneg t
  have h2 : (3 * t - 4 * t ^ 3) ^ 2 = t ^ 2 * (3 - 4 * t ^ 2) ^ 2 := by ring
  have h3 : (3 - 4 * t ^ 2) ^ 2 ≤ 9 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 ht0]
theorem tf_crit {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (c : ℂ) (hc : ‖c‖ = 1) : (((Finset.range (rimM δ)).filter
    (fun j => ∃ u : R2d, ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ 10000 := by
  set v : R2d := Erdos99.toC.symm c with hv
  have hcv : Erdos99.toC v = c := Erdos99.toC.apply_symm_apply c
  have hv1 : ‖-v‖ = 1 := by rw [norm_neg, hv, LinearIsometryEquiv.norm_map, hc]
  have h2 := tf_count h0 (m := 6) (by norm_num) hv1 (s := 50 * δ) (by positivity)
  have h3 : ((Finset.range (rimM δ)).filter
      (fun j => ∃ u : R2d, ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card ≤
      ((Finset.range (rimM δ)).filter (fun j : ℕ => ‖e ((6 : ℕ) * (2 * Real.pi * j / rimM δ)) - -v‖ ≤ 50 * δ)).card := by
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨hjr, u, hu, hu1, hu2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjr, ?_⟩
    obtain ⟨β, -, rfl⟩ := exists_e_eq hu
    rw [tf_dir6_e, ← hcv, ← map_sub, LinearIsometryEquiv.norm_map] at hu1
    unfold rimTan rimPt at hu2
    set a : ℝ := 2 * Real.pi * j / rimM δ
    rw [J_e, cross_e_e] at hu2
    have h4 := tf_six_close β (a + Real.pi / 2)
    have h5 : e (6 * (a + Real.pi / 2)) = -e (6 * a) := by
      rw [show 6 * (a + Real.pi / 2) = 6 * a + Real.pi + 2 * Real.pi by ring, e_add_two_pi, e_add_pi]
    rw [h5] at h4
    show ‖e ((6 : ℕ) * a) - -v‖ ≤ 50 * δ
    have h6 : e ((6 : ℕ) * a) - -v = (e (6 * β) - -e (6 * a)) - (e (6 * β) - v) := by
      push_cast
      abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h7 := tf_M_mul_le h0 h1
  have h8 : (((Finset.range (rimM δ)).filter
      (fun j => ∃ u : R2d, ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ _ :=
    (Nat.cast_le.2 h3).trans h2
  refine h8.trans ?_
  push_cast
  linarith
theorem tf_norm_rimTan (δ : ℝ) (j : ℕ) : ‖rimTan δ j‖ = 1 := by
  unfold rimTan
  rw [norm_J, tf_norm_rimPt]
theorem tf_cross_J_left (t u : R2d) : cross (J t) u = -inner ℝ t u := by
  rw [← inner_J_left, J_J, inner_neg_left]
theorem tf_cross_cutPos (δ : ℝ) (j : ℕ) (u : R2d) :
    cross (cutPos δ j) u = cross (rimTan δ j) u - 4 * δ * inner ℝ (rimTan δ j) u := by
  unfold cutPos
  rw [cross_add_left, cross_smul_left, tf_cross_J_left]
  ring
theorem tf_cross_cutNeg (δ : ℝ) (j : ℕ) (u : R2d) :
    cross (cutNeg δ j) u = cross (rimTan δ j) u + 4 * δ * inner ℝ (rimTan δ j) u := by
  unfold cutNeg
  rw [sub_eq_add_neg, ← neg_smul, cross_add_left, cross_smul_left, tf_cross_J_left]
  ring
theorem tf_abs_cross_le (t u : R2d) : |cross t u| ≤ ‖t‖ * ‖u‖ := by
  rw [← inner_J_left, ← norm_J t]
  exact abs_real_inner_le_norm _ _
theorem tf_cutPos_ne {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : cutPos δ j ≠ 0 := by
  intro h
  have h1 := tf_cross_cutPos δ j (rimTan δ j)
  rw [h, cross_self, real_inner_self_eq_norm_sq, tf_norm_rimTan] at h1
  have h2 : cross (0 : R2d) (rimTan δ j) = 0 := by simp [cross]
  rw [h2] at h1
  linarith
theorem tf_cutNeg_ne {δ : ℝ} (h0 : 0 < δ) (j : ℕ) : cutNeg δ j ≠ 0 := by
  intro h
  have h1 := tf_cross_cutNeg δ j (rimTan δ j)
  rw [h, cross_self, real_inner_self_eq_norm_sq, tf_norm_rimTan] at h1
  have h2 : cross (0 : R2d) (rimTan δ j) = 0 := by simp [cross]
  rw [h2] at h1
  linarith
theorem tf_near_tan {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) {t u : R2d} (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) (h : ‖u - t‖ ≤ 2 * δ) :
    |cross t u| ≤ 2 * δ ∧ 1 / 2 < inner ℝ t u := by
  constructor
  · have h2 : cross t u = cross t (u - t) := by
      rw [sub_eq_add_neg, cross_add_right, ← neg_one_smul ℝ t, cross_smul_right, cross_self]
      ring
    rw [h2]
    refine (tf_abs_cross_le _ _).trans ?_
    rw [ht, one_mul]
    exact h
  · have h3 := norm_sub_sq_real u t
    rw [hu, ht, real_inner_comm] at h3
    have h4 : ‖u - t‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
theorem tf_sign_pos_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (u : R2d) (hu : ‖u‖ = 1)
    (h : ‖u - rimTan δ j‖ ≤ 2 * δ) : Real.sign (cross (cutPos δ j) u) = -1 := by
  obtain ⟨h2, h3⟩ := tf_near_tan h0 h1 (tf_norm_rimTan δ j) hu h
  apply Real.sign_of_neg
  rw [tf_cross_cutPos]
  nlinarith [(abs_le.1 h2).2]
theorem tf_sign_neg_near {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) (j : ℕ) (u : R2d) (hu : ‖u‖ = 1)
    (h : ‖u - rimTan δ j‖ ≤ 2 * δ) : Real.sign (cross (cutNeg δ j) u) = 1 := by
  obtain ⟨h2, h3⟩ := tf_near_tan h0 h1 (tf_norm_rimTan δ j) hu h
  apply Real.sign_of_pos
  rw [tf_cross_cutNeg]
  nlinarith [(abs_le.1 h2).1]
theorem tf_sign_add {x y : ℝ} (h : |y| < |x|) : Real.sign (x + y) = Real.sign x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx] at h1 h2
    rw [Real.sign_of_neg hx, Real.sign_of_neg (by linarith)]
  · rw [hx, abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg y))
  · rw [abs_of_pos hx] at h1 h2
    rw [Real.sign_of_pos hx, Real.sign_of_pos (by linarith)]
theorem tf_abs_four_inner {δ : ℝ} (h0 : 0 < δ) {t u : R2d} (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) : |4 * δ * inner ℝ t u| ≤ 4 * δ := by
  have h1 := abs_real_inner_le_norm t u
  rw [ht, hu, one_mul] at h1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * δ)]
  exact mul_le_of_le_one_right (by positivity) h1
theorem tf_sign_pos_far {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (u : R2d) (hu : ‖u‖ = 1) (h : 8 * δ < |cross (rimTan δ j) u|) :
    Real.sign (cross (cutPos δ j) u) = Real.sign (cross (rimTan δ j) u) := by
  rw [tf_cross_cutPos, sub_eq_add_neg]
  refine tf_sign_add ?_
  rw [abs_neg]
  linarith [tf_abs_four_inner h0 (tf_norm_rimTan δ j) hu]
theorem tf_sign_neg_far {δ : ℝ} (h0 : 0 < δ) (j : ℕ) (u : R2d) (hu : ‖u‖ = 1) (h : 8 * δ < |cross (rimTan δ j) u|) :
    Real.sign (cross (cutNeg δ j) u) = Real.sign (cross (rimTan δ j) u) := by
  rw [tf_cross_cutNeg]
  refine tf_sign_add ?_
  linarith [tf_abs_four_inner h0 (tf_norm_rimTan δ j) hu]
theorem tentFacts {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 1000) : TentFacts δ where
  tent_nonneg := tf_tent_nonneg δ
  coreTent_nonneg := tf_coreTent_nonneg δ
  sum_eq := tf_sum_eq h0 h1
  core_zero := tf_core_zero δ
  core_one := tf_core_one h0
  lip := tf_lip h0 h1
  supp := tf_supp δ
  near := tf_near h0 h1
  crit := tf_crit h0 h1
  cutPos_ne := tf_cutPos_ne h0
  cutNeg_ne := tf_cutNeg_ne h0
  sign_pos_near := tf_sign_pos_near h0 h1
  sign_neg_near := tf_sign_neg_near h0 h1
  sign_pos_far := tf_sign_pos_far h0
  sign_neg_far := tf_sign_neg_far h0
end
end E99Hoop.SecOne
end

section -- E99Hoop.Cut.Statement
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def lvl (z₀ : R2d) (φ : ℝ) (z : R2d) : ℝ := inner ℝ (z - z₀) (e (φ + π / 2))
def pos (z₀ : R2d) (φ : ℝ) (z : R2d) : ℝ := inner ℝ (z - z₀) (e φ)
theorem mem_slab {z₀ z : R2d} {φ l a c : ℝ} : z ∈ slab z₀ φ l a c ↔ |pos z₀ φ z| ≤ l ∧ a ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ c := Iff.rfl
structure Cut where
  θ : ℝ
  o : R2d
  z₀ : R2d
  φ : ℝ
  ℓ : ℝ
  σ : ℝ
  c : ℝ
namespace Cut
variable (Q : Cut)
abbrev lat : Set R2d := unitLattice Q.θ Q.o
abbrev lv (z : R2d) : ℝ := lvl Q.z₀ Q.φ z
abbrev ps (z : R2d) : ℝ := pos Q.z₀ Q.φ z
def column : Set R2d := {z | |Q.ps z| ≤ Q.ℓ / 2}
def Above (p : R2d) : Prop := Q.c + 3 < Q.lv p ∨ ∃ x ∈ Q.lat, dist p x ≤ Q.σ ∧ Q.c < Q.lv x
open Classical in
def up (𝒯 : Finset (Finset R2d)) : Finset (Finset R2d) := 𝒯.filter fun T => AdmissibleF T ∧ centroid T ∈ Q.column ∧ ∃ p ∈ T, Q.Above p
open Classical in
def lowEdges (𝒯 : Finset (Finset R2d)) : Finset (R2d × R2d) := (bdry (Q.up 𝒯)).filter fun e => ¬ Q.Above e.1 ∧ ¬ Q.Above e.2
def upSet (𝒯 : Finset (Finset R2d)) : Set R2d := ⋃ T ∈ Q.up 𝒯, hull T
def lowTri : Set R2d :=
  {z | ∃ a ∈ Q.lat, ∃ k : ℕ, Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c ∧
    z ∈ convexHull ℝ {a, nbr Q.θ a k, nbr Q.θ a (k + 1)}}
def D (d a : R2d) : Set R2d :=
  {z | ∃ k : ℕ, 0 < cross (e (Q.θ + k * (π / 3))) d * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) ∧
    z ∈ convexHull ℝ {a, nbr Q.θ a k, nbr Q.θ a (k + 1)}}
def lowD (d : R2d) : Set R2d := ⋃ a ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c}, Q.D d a
def Skew (d : R2d) : Prop := ‖d‖ = 1 ∧ ∀ k : ℕ, 1 / 10 ≤ |cross d (e (Q.θ + k * (π / 3)))|
structure TopPath (z : ℕ → R2d) (m : ℕ) : Prop where
  site : ∀ j ≤ m, z j ∈ Q.lat
  step : ∀ j < m, dist (z j) (z (j + 1)) = 1
  level : ∀ j ≤ m, Q.c - 1 < Q.lv (z j) ∧ Q.lv (z j) ≤ Q.c
  forth : ∀ j < m, 1 / 2 ≤ Q.ps (z (j + 1)) - Q.ps (z j)
  apex : ∀ j < m, Q.c < Q.lv (z j + rot (π / 3) (z (j + 1) - z j))
  first : -(Q.ℓ / 2) ≤ Q.ps (z 0) ∧ Q.ps (z 0) < -(Q.ℓ / 2) + 1
  last : Q.ℓ / 2 - 1 < Q.ps (z m) ∧ Q.ps (z m) ≤ Q.ℓ / 2
end Cut
open Classical in
structure IsCut (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (Q : Cut) (E : ℝ) : Prop where
  edges : ∃ (z : ℕ → R2d) (m : ℕ), Q.TopPath z m ∧ ∃ (I : Finset ℕ) (g : ℕ → R2d × R2d), I ⊆ Finset.range m ∧ Set.InjOn g I ∧
    (∀ j ∈ I, g j ∈ Q.lowEdges 𝒯 ∧ dist (g j).1 (z j) ≤ Q.σ ∧ dist (g j).2 (z (j + 1)) ≤ Q.σ) ∧
    (m : ℝ) - I.card ≤ E ∧ ((Q.lowEdges 𝒯).card : ℝ) - I.card ≤ E
  entries : ∀ d : R2d, Q.Skew d → GenDir Y d →
    √3 / 4 * (((IsDelaunay.ent Y (Q.up 𝒯) d).filter fun v => ¬ Q.Above v).card +
        ((IsDelaunay.ent Y (Q.up 𝒯) (-d)).filter fun v => ¬ Q.Above v).card : ℝ) ≤
      (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + E
  cover : (volume ({z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri))).toReal ≤ E
  below : (volume (Q.upSet 𝒯 ∩ Q.lowTri)).toReal ≤ E
def CutLemma : Prop :=
  ∃ C : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : R2d) (φ ℓ ca cb σ m θ : ℝ) (o : R2d), 1 ≤ ℓ → ca + 100 ≤ cb → 0 ≤ σ → σ ≤ 1 / 100 → 0 ≤ m →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) → Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) ca cb) σ m →
      ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ IsCut Y 𝒯 ⟨θ, o, z₀, φ, ℓ, σ, c⟩ (C * (σ * ℓ + m / (cb - ca) + 1))
end
end E99Hoop
end

section -- E99Hoop.Lattice.Near
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat.WB
noncomputable section
def cw (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
theorem cw_add (x y : ℝ) : cw (x + y) = cw x * cw y := by
  rw [cw, cw, cw, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem norm_cw (x : ℝ) : ‖cw x‖ = 1 := by
  rw [cw, mul_comm, Complex.norm_exp_ofReal_mul_I]
theorem cw_zero : cw 0 = 1 := by simp [cw]
theorem cw_int (m : ℤ) : cw (2 * π * m) = 1 := by
  rw [cw, Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩
theorem norm_cw_sub_sq (x y : ℝ) : ‖cw x - cw y‖ ^ 2 = 2 - 2 * Real.cos (x - y) := by
  have h : ∀ t : ℝ, cw t = ⟨Real.cos t, Real.sin t⟩ := by
    intro t
    apply Complex.ext
    · rw [cw, mul_comm, Complex.exp_ofReal_mul_I_re]
    · rw [cw, mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, h, h, Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im]
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y
theorem two_sub_cos_le (x : ℝ) : 2 - 2 * Real.cos x ≤ x ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
theorem norm_cw_sub_le (x y : ℝ) : ‖cw x - cw y‖ ≤ |x - y| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_cw_sub_sq, sq_abs]
  exact two_sub_cos_le _
theorem cos_near {x s : ℝ} (hs : 0 ≤ s) (h : 2 - 2 * Real.cos x ≤ s ^ 2) : ∃ m : ℤ, |x - 2 * π * m| ≤ 2 * s := by
  have hp := Real.pi_pos
  refine ⟨round (x / (2 * π)), ?_⟩
  set m := round (x / (2 * π)) with hm
  have h1 : |x - 2 * π * m| ≤ π := by
    have h2 := abs_sub_round (x / (2 * π))
    have h3 : x - 2 * π * m = (x / (2 * π) - m) * (2 * π) := by field_simp
    rw [h3, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    nlinarith
  have h2 := Real.cos_le_one_sub_mul_cos_sq h1
  have h3 : Real.cos (x - 2 * π * m) = Real.cos x := by
    rw [show x - 2 * π * m = x - m * (2 * π) by ring, Real.cos_sub_int_mul_two_pi]
  rw [h3] at h2
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h4 : 2 / π ^ 2 * (x - 2 * π * m) ^ 2 * 2 ≤ s ^ 2 := by linarith
  have h5 : (x - 2 * π * m) ^ 2 * 4 ≤ s ^ 2 * π ^ 2 := by
    have : 2 / π ^ 2 * (x - 2 * π * m) ^ 2 * 2 * π ^ 2 = (x - 2 * π * m) ^ 2 * 4 := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  nlinarith [Real.pi_le_four, sq_nonneg s, mul_nonneg (sq_nonneg s) (show 0 ≤ 16 - π ^ 2 by nlinarith [Real.pi_le_four])]
theorem cw_near {x y s : ℝ} (h : ‖cw x - cw y‖ ≤ s) : ∃ m : ℤ, |x - y - 2 * π * m| ≤ 2 * s := by
  have h0 := (norm_nonneg _).trans h
  refine cos_near h0 ?_
  rw [← norm_cw_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2
theorem norm_e_sub_sq (α β : ℝ) : ‖e α - e β‖ ^ 2 = 2 - 2 * Real.cos (α - β) := by
  rw [norm_sq_eq, Real.cos_sub]
  simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
  linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β
theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_e_sub_sq, sq_abs]
  exact two_sub_cos_le _
theorem e_near {α β s : ℝ} (h : ‖e α - e β‖ ≤ s) : ∃ m : ℤ, |α - β - 2 * π * m| ≤ 2 * s := by
  have h0 := (norm_nonneg _).trans h
  refine cos_near h0 ?_
  rw [← norm_e_sub_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2
theorem norm_rot_sub_le (ω : ℝ) (v : R2d) : ‖rot ω v - v‖ ≤ |ω| * ‖v‖ := by
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [mul_pow, sq_abs]
  have h : ‖rot ω v - v‖ ^ 2 = (2 - 2 * Real.cos ω) * ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq ω
  rw [h]
  exact mul_le_mul_of_nonneg_right (two_sub_cos_le ω) (sq_nonneg _)
theorem pick (θ θ₁ : ℝ) (o : R2d) : ∃ δ : ℝ, |δ| ≤ π / 6 ∧ unitLattice (θ + δ) o = unitLattice θ₁ o := by
  have hp := Real.pi_pos
  set m := round ((θ₁ - θ) / (π / 3)) with hm
  refine ⟨θ₁ - θ - m * (π / 3), ?_, ?_⟩
  · have h2 := abs_sub_round ((θ₁ - θ) / (π / 3))
    rw [← hm] at h2
    have h3 : θ₁ - θ - m * (π / 3) = ((θ₁ - θ) / (π / 3) - m) * (π / 3) := by field_simp
    rw [h3, abs_mul, abs_of_pos (show (0 : ℝ) < π / 3 by positivity)]
    nlinarith
  · rw [← unitLattice_add_int_mul θ₁ o (-m)]
    congr 1
    push_cast
    ring
theorem site_near {θ θ' s : ℝ} {o o' p p' q : R2d} (h : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o')
    (hpp : dist p p' ≤ s) (hq : q ∈ unitLattice θ o) : ∃ q' ∈ unitLattice θ' o', dist q q' ≤ s * (1 + dist q p) := by
  obtain ⟨a, b, hab⟩ := sub_mem_latVec hq hp
  have h1 : rot (θ' - θ) (q - p) ∈ latVec θ' := by
    refine ⟨a, b, ?_⟩
    rw [hab, rot_add, rot_smul, rot_smul, rot_e, rot_e]
    congr 3 <;> ring_nf
  refine ⟨p' + rot (θ' - θ) (q - p), add_mem_unitLattice hp' h1, ?_⟩
  have h2 : q - (p' + rot (θ' - θ) (q - p)) = (p - p') - (rot (θ' - θ) (q - p) - (q - p)) := by abel
  rw [dist_eq_norm, h2]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_rot_sub_le (θ' - θ) (q - p)
  rw [← dist_eq_norm q p] at h3
  rw [← dist_eq_norm p p']
  have h4 := mul_le_mul_of_nonneg_right h (dist_nonneg (x := q) (y := p))
  linarith
theorem pair {Y : Set R2d} {z z' y o o' : R2d} {θ θ' r r' : ℝ} (h : LocFit Y z θ o r) (h' : LocFit Y z' θ' o' r') (hz : dist z z' ≤ 1)
    (hy : y ∈ Y) (hyz : dist y z ≤ 1) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hs : r + r' ≤ 1 / 10) :
    (∃ k : ℤ, |θ' - θ - k * (π / 3)| ≤ 4 * (r + r')) ∧ ∃ p ∈ unitLattice θ o, ∃ p' ∈ unitLattice θ' o', dist p z ≤ 2 ∧ dist p p' ≤ r + r' := by
  obtain ⟨p, hp, hyp⟩ := h.1 y hy (by linarith)
  obtain ⟨p', hp', hyp'⟩ := h'.1 y hy (by linarith [dist_triangle y z z'])
  have hpz : dist p z ≤ 2 := by linarith [dist_triangle p y z, dist_comm p y]
  have hpp : dist p p' ≤ r + r' := by linarith [dist_triangle p y p', dist_comm p y]
  have hq : p + e θ ∈ unitLattice θ o := add_mem_unitLattice hp ⟨1, 0, by simp⟩
  have hqp : dist (p + e θ) p = 1 := by rw [dist_eq_norm, add_sub_cancel_left, norm_e]
  have hqz : dist (p + e θ) z ≤ 3 := by linarith [dist_triangle (p + e θ) p z]
  obtain ⟨y₂, hy₂, hqy⟩ := h.2 _ hq (by linarith)
  obtain ⟨q', hq', hyq⟩ := h'.1 y₂ hy₂ (by linarith [dist_triangle y₂ (p + e θ) z, dist_triangle y₂ z z', dist_comm y₂ (p + e θ)])
  have hv := sub_mem_latVec hq' hp'
  have hve : ‖(q' - p') - e θ‖ ≤ 2 * (r + r') := by
    have e1 : (q' - p') - e θ = (q' - (p + e θ)) + (p - p') := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_triangle q' y₂ (p + e θ), dist_comm q' y₂, dist_comm y₂ (p + e θ)]
  have hn : ‖q' - p'‖ = 1 := by
    have h1 := abs_norm_sub_norm_le (q' - p') (e θ)
    rw [norm_e] at h1
    have h2 := abs_le.1 (h1.trans hve)
    obtain ⟨a, b, hab⟩ := hv
    have h3 := norm_sq_lat θ' a b
    rw [← hab] at h3
    have h4 : ‖q' - p'‖ ^ 2 < 2 := by nlinarith [norm_nonneg (q' - p')]
    have h5 : 0 < ‖q' - p'‖ ^ 2 := by
      have : 0 < ‖q' - p'‖ := by linarith
      positivity
    rw [h3] at h4 h5
    have h6 : a ^ 2 + a * b + b ^ 2 < 2 := by exact_mod_cast h4
    have h7 : 0 < a ^ 2 + a * b + b ^ 2 := by exact_mod_cast h5
    have h8 : a ^ 2 + a * b + b ^ 2 = 1 := by omega
    have h9 : ‖q' - p'‖ ^ 2 = 1 := by rw [h3]; exact_mod_cast h8
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h9
  obtain ⟨k, -, hk⟩ := exists_e_of_mem_latVec hv hn
  rw [hk] at hve
  obtain ⟨m, hm⟩ := e_near hve
  refine ⟨⟨6 * m - k, ?_⟩, p, hp, p', hp', hpz, hpp⟩
  rw [show θ' - θ - ((6 * m - k : ℤ) : ℝ) * (π / 3) = θ' + k * (π / 3) - θ - 2 * π * m by push_cast; ring]
  linarith
def Rig (Y : Set R2d) (z : R2d) (ρ : ℝ) : Prop :=
  (∀ w, dist w z ≤ 5 → ∃ y ∈ Y, dist y w ≤ 1) ∧ ∀ w, dist w z ≤ 1 → ∃ θ o, LocFit Y w θ o ρ
theorem fit_ext {Y : Set R2d} {z o p : R2d} {θ ρ : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000) (h : LocFit Y z θ o ρ)
    (hp : p ∈ unitLattice θ o) (hd : dist p z ≤ 11 / 2) : ∃ y ∈ Y, dist p y ≤ 70 * ρ := by
  set w : R2d := z + (1 / 6 : ℝ) • (p - z) with hw
  have hwz : dist w z ≤ 1 := by
    rw [hw, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hpw : dist p w ≤ 23 / 5 := by
    rw [dist_eq_norm, show p - w = (5 / 6 : ℝ) • (p - z) by rw [hw]; module, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨θ₂, o₂, h₂⟩ := hR.2 w hwz
  obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
  obtain ⟨⟨k, hk⟩, q, hq, q', hq', hqz, hqq⟩ := pair h h₂ (by rw [dist_comm]; exact hwz) hy hyz h0 h0 (by linarith)
  rw [← unitLattice_add_int_mul θ₂ o₂ (-k)] at hq'
  obtain ⟨p₂, hp₂, hpp⟩ := site_near (s := 8 * ρ) (by
    rw [show θ₂ + ((-k : ℤ) : ℝ) * (π / 3) - θ = θ₂ - θ - k * (π / 3) by push_cast; ring]
    linarith) hq hq' (by linarith) hp
  rw [unitLattice_add_int_mul] at hp₂
  have hpq : dist p q ≤ 15 / 2 := by linarith [dist_triangle p z q, dist_comm q z]
  have h3 : dist p p₂ ≤ 68 * ρ := by nlinarith
  obtain ⟨y₂, hy₂, h4⟩ := h₂.2 p₂ hp₂ (by linarith [dist_triangle p₂ p w, dist_comm p p₂])
  exact ⟨y₂, hy₂, by linarith [dist_triangle p p₂ y₂]⟩
theorem fit_near {Y : Set R2d} {z o o' p p' : R2d} {θ θ' ρ s : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000) (h : LocFit Y z θ o ρ)
    (hs : s ≤ 1 / 100) (hθ : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o') (hpz : dist p z ≤ 2)
    (hpp : dist p p' ≤ s) : LocFit Y z θ' o' (70 * ρ + 10 * s) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hθ
  constructor
  · intro y hy hyz
    obtain ⟨q, hq, hyq⟩ := h.1 y hy hyz
    obtain ⟨q', hq', hqq⟩ := site_near hθ hp hp' hpp hq
    refine ⟨q', hq', ?_⟩
    have h2 : dist q p ≤ 8 := by linarith [dist_triangle q y p, dist_triangle y z p, dist_comm q y, dist_comm p z]
    have h3 := dist_triangle y q q'
    nlinarith
  · intro q' hq' hqz
    obtain ⟨q, hq, hqq⟩ := site_near (s := s) (by rw [abs_sub_comm]; exact hθ) hp' hp (by rw [dist_comm]; exact hpp) hq'
    have h2 : dist q' p' ≤ 8 := by linarith [dist_triangle q' z p', dist_triangle z p p', dist_comm p z]
    have h4 : dist q' q ≤ 9 * s := by nlinarith
    obtain ⟨y, hy, hqy⟩ := fit_ext hR h0 h1 h hq (by linarith [dist_triangle q q' z, dist_comm q q'])
    exact ⟨y, hy, by linarith [dist_triangle q' q y]⟩
theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem two_div_sqrt3 : (2 / √3 : ℝ) = 2 * √3 / 3 := by
  have h : √3 ≠ 0 := by positivity
  field_simp
  rw [sq, sqrt3_sq]
theorem two_div_sqrt3_le : (2 / √3 : ℝ) ≤ 6 / 5 := by
  rw [two_div_sqrt3]
  have : √3 ≤ 9 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith
theorem dv0 (θ : ℝ) : dv θ 0 = J (e θ) := by
  rw [dv, J_e]
  congr 1
  simp
theorem dv1 (θ : ℝ) : dv θ 1 = -((1 / 2 : ℝ) • J (e θ)) - (√3 / 2) • e θ := by
  rw [dv, show θ + π / 2 + 2 * π * (((1 : Fin 3).val : ℕ) : ℝ) / 3 = (θ + π / 6) + π by simp; ring, e_add_pi]
  apply ext2
  · simp [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
theorem dv2 (θ : ℝ) : dv θ 2 = -((1 / 2 : ℝ) • J (e θ)) + (√3 / 2) • e θ := by
  rw [dv, show θ + π / 2 + 2 * π * (((2 : Fin 3).val : ℕ) : ℝ) / 3 = (θ - π / 6) + 2 * π by simp; ring, e_add_two_pi]
  apply ext2
  · simp [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
theorem dv_sum (θ : ℝ) : dv θ 0 + dv θ 1 + dv θ 2 = 0 := by
  rw [dv0, dv1, dv2]
  module
theorem norm_dv (θ : ℝ) (i : Fin 3) : ‖dv θ i‖ = 1 := norm_e _
theorem norm_av_le (θ : ℝ) (i : Fin 3) : ‖av θ i‖ ≤ 6 / 5 := by
  rw [av, norm_smul, norm_dv, mul_one, Real.norm_of_nonneg (by positivity)]
  exact two_div_sqrt3_le
theorem norm_av_sub_le (θ θ' : ℝ) (i : Fin 3) : ‖av θ' i - av θ i‖ ≤ 6 / 5 * |θ' - θ| := by
  rw [av, av, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h : ‖dv θ' i - dv θ i‖ ≤ |θ' - θ| := by
    refine (norm_e_sub_le _ _).trans (le_of_eq ?_)
    congr 1
    ring
  exact mul_le_mul two_div_sqrt3_le h (norm_nonneg _) (by norm_num)
theorem e60 (θ : ℝ) : e (θ + π / 3) = (1 / 2 : ℝ) • e θ + (√3 / 2) • J (e θ) := by
  apply ext2
  · simp [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  · simp [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
theorem inner_e_self (θ : ℝ) : inner ℝ (e θ) (e θ) = 1 := by rw [inner_e_e, sub_self, Real.cos_zero]
theorem inner_J_e_self (θ : ℝ) : inner ℝ (J (e θ)) (J (e θ)) = 1 := by rw [inner_J_J, inner_e_self]
theorem inner_J_e (θ : ℝ) : inner ℝ (J (e θ)) (e θ) = 0 := by rw [real_inner_comm, inner_J_self]
theorem inner_av (θ a b : ℝ) : inner ℝ (av θ 0) (a • e θ + b • e (θ + π / 3)) = b ∧
    inner ℝ (av θ 1) (a • e θ + b • e (θ + π / 3)) = -a - b ∧ inner ℝ (av θ 2) (a • e θ + b • e (θ + π / 3)) = a := by
  have h1 := inner_e_self θ
  have h2 := inner_J_e_self θ
  have h3 := inner_J_e θ
  have h4 := inner_J_self (e θ)
  have h5 := sqrt3_sq
  rw [av, av, av, dv0, dv1, dv2, e60, two_div_sqrt3]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, h1, h2, h3, h4,
    RCLike.conj_to_real]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination b / 3 * h5
  · linear_combination (-a / 3 - b / 3) * h5
  · linear_combination (a / 3) * h5
theorem inner_av_int {θ : ℝ} {v : R2d} (hv : v ∈ latVec θ) (i : Fin 3) : ∃ m : ℤ, inner ℝ (av θ i) v = m := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨h0, h1, h2⟩ := inner_av θ a b
  fin_cases i
  · exact ⟨b, h0⟩
  · exact ⟨-a - b, by push_cast; exact h1⟩
  · exact ⟨a, h2⟩
theorem exists_coord (θ : ℝ) (v : R2d) : ∃ a b : ℝ, v = a • e θ + b • e (θ + π / 3) := by
  refine ⟨inner ℝ (e θ) v - inner ℝ (J (e θ)) v * (√3 / 3), inner ℝ (J (e θ)) v * (2 * √3 / 3), ?_⟩
  rw [e60]
  have h5 := sqrt3_sq
  have h6 := Real.sin_sq_add_cos_sq θ
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination (-(v 0)) * h6 - (-(Real.sin θ) * v 0 + Real.cos θ * v 1) * (-(Real.sin θ)) / 3 * h5
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination (-(v 1)) * h6 - (-(Real.sin θ) * v 0 + Real.cos θ * v 1) * (Real.cos θ) / 3 * h5
def bw (θ : ℝ) (o : R2d) (i : Fin 3) (z : R2d) : ℂ := cw (2 * π * inner ℝ (av θ i) (z - o))
theorem norm_bw (θ : ℝ) (o : R2d) (i : Fin 3) (z : R2d) : ‖bw θ o i z‖ = 1 := norm_cw _
theorem bw_site {θ : ℝ} {o p : R2d} (hp : p ∈ unitLattice θ o) (i : Fin 3) (z : R2d) : bw θ o i z = bw θ p i z := by
  obtain ⟨m, hm⟩ := inner_av_int (mem_unitLattice_iff_sub.1 hp) i
  rw [bw, bw, show z - o = (z - p) + (p - o) by abel, inner_add_right, hm, mul_add, cw_add, cw_int, mul_one]
theorem bw_shift (θ : ℝ) (o p : R2d) (i : Fin 3) (z : R2d) : bw θ o i z = bw θ p i z * bw θ o i p := by
  rw [bw, bw, bw, ← cw_add, ← mul_add, ← inner_add_right]
  congr 3
  abel
theorem bw_near {θ θ' s : ℝ} {o o' p p' : R2d} (h : |θ' - θ| ≤ s) (hp : p ∈ unitLattice θ o) (hp' : p' ∈ unitLattice θ' o')
    (hpp : dist p p' ≤ s) (i : Fin 3) (z : R2d) : ‖bw θ' o' i z - bw θ o i z‖ ≤ 8 * s * (1 + dist z p) := by
  rw [bw_site hp, bw_site hp', bw, bw]
  refine (norm_cw_sub_le _ _).trans ?_
  have h1 : 2 * π * inner ℝ (av θ' i) (z - p') - 2 * π * inner ℝ (av θ i) (z - p) =
      2 * π * (inner ℝ (av θ' i - av θ i) (z - p) + inner ℝ (av θ' i) (p - p')) := by
    rw [show z - p' = (z - p) + (p - p') by abel, inner_add_right, inner_sub_left]
    ring
  have h2 : |inner ℝ (av θ' i - av θ i) (z - p)| ≤ 6 / 5 * s * dist z p := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((norm_av_sub_le _ _ _).trans (by linarith)) (norm_nonneg _)
  have h3 : |inner ℝ (av θ' i) (p - p')| ≤ 6 / 5 * s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul (norm_av_le _ _) hpp dist_nonneg (by norm_num)
  have h4 := abs_add_le (inner ℝ (av θ' i - av θ i) (z - p)) (inner ℝ (av θ' i) (p - p'))
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h
  rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
  have h5 : |inner ℝ (av θ' i - av θ i) (z - p) + inner ℝ (av θ' i) (p - p')| ≤ 6 / 5 * (s * (1 + dist z p)) := by linarith
  have h6 : 0 ≤ s * (1 + dist z p) := by positivity
  have h7 : 2 * π ≤ 32 / 5 := by linarith [Real.pi_lt_d2]
  calc 2 * π * _ ≤ 32 / 5 * (6 / 5 * (s * (1 + dist z p))) := mul_le_mul h7 h5 (abs_nonneg _) (by norm_num)
    _ ≤ 8 * s * (1 + dist z p) := by linarith
theorem exists_site {θ s : ℝ} {o p : R2d} (h : ∀ i, ‖bw θ o i p - 1‖ ≤ s) : ∃ p' ∈ unitLattice θ o, dist p p' ≤ s := by
  have key : ∀ i, ∃ m : ℤ, |inner ℝ (av θ i) (p - o) - m| ≤ s / 3 := by
    intro i
    have h1 := h i
    rw [bw, ← cw_zero] at h1
    obtain ⟨m, hm⟩ := cw_near h1
    refine ⟨m, ?_⟩
    rw [sub_zero, ← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at hm
    have h2 := Real.pi_gt_three
    have h3 := abs_nonneg (inner ℝ (av θ i) (p - o) - m)
    nlinarith
  obtain ⟨a, b, hab⟩ := exists_coord θ (p - o)
  obtain ⟨h0, h1, -⟩ := inner_av θ a b
  obtain ⟨m0, hm0⟩ := key 0
  obtain ⟨m1, hm1⟩ := key 1
  rw [hab, h0] at hm0
  rw [hab, h1] at hm1
  refine ⟨o + (((-m0 - m1 : ℤ) : ℝ) • e θ + ((m0 : ℤ) : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, ?_⟩
  have e1 : p - (o + (((-m0 - m1 : ℤ) : ℝ) • e θ + ((m0 : ℤ) : ℝ) • e (θ + π / 3))) =
      (a + m0 + m1) • e θ + (b - m0) • e (θ + π / 3) := by
    rw [← sub_sub, hab]
    push_cast
    module
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |a + m0 + m1| ≤ 2 * (s / 3) := by
    rw [show a + m0 + m1 = -((-a - b - m1) + (b - m0)) by ring, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  linarith
theorem rel_eq (θ : ℝ) (o : R2d) (θ' : ℝ) (o' : R2d) (i : Fin 3) (z : R2d) :
    rel θ o θ' o' i z = bw θ' o' i z * cw (-(2 * π * inner ℝ (av θ i) (z - o))) := by
  rw [bw, ← cw_add, rel, cw]
  congr 4
  ring
theorem norm_rel (θ : ℝ) (o : R2d) (θ' : ℝ) (o' : R2d) (i : Fin 3) (z : R2d) : ‖rel θ o θ' o' i z‖ = 1 := by
  rw [rel_eq, norm_mul, norm_bw, norm_cw, mul_one]
theorem norm_rel_sub (θ : ℝ) (o : R2d) (θ₁ : ℝ) (o₁ : R2d) (θ₂ : ℝ) (o₂ : R2d) (i : Fin 3) (z : R2d) :
    ‖rel θ o θ₁ o₁ i z - rel θ o θ₂ o₂ i z‖ = ‖bw θ₁ o₁ i z - bw θ₂ o₂ i z‖ := by
  rw [rel_eq, rel_eq, ← sub_mul, norm_mul, norm_cw, mul_one]
theorem rel_self (θ : ℝ) (o : R2d) (i : Fin 3) (z : R2d) : rel θ o θ o i z = 1 := by
  rw [rel, sub_self, mul_zero]
  simp
theorem av_sum (θ : ℝ) (v : R2d) : inner ℝ (av θ 0) v + inner ℝ (av θ 1) v + inner ℝ (av θ 2) v = 0 := by
  rw [← inner_add_left, ← inner_add_left, av, av, av, ← smul_add, ← smul_add, dv_sum, smul_zero, inner_zero_left]
theorem rel_prod (θ : ℝ) (o : R2d) (θ' : ℝ) (o' z : R2d) : rel θ o θ' o' 0 z * rel θ o θ' o' 1 z * rel θ o θ' o' 2 z = 1 := by
  have h : ∀ i, rel θ o θ' o' i z = cw (2 * π * (inner ℝ (av θ' i) (z - o') - inner ℝ (av θ i) (z - o))) := fun _ => rfl
  rw [h, h, h, ← cw_add, ← cw_add, ← cw_zero]
  congr 1
  linear_combination 2 * π * av_sum θ' (z - o') - 2 * π * av_sum θ (z - o)
theorem nd_add (θ : ℝ) (x : R2d) (n : G) (j : Fin 3) : nd θ x (n + E j) = nd θ x n + dv θ j := by
  have h : dv θ 2 = -dv θ 0 - dv θ 1 := by
    rw [← sub_eq_zero, ← dv_sum θ]
    abel
  fin_cases j
  · simp only [nd, Fin.zero_eta, E_zero, Prod.fst_add, Prod.snd_add]
    push_cast
    module
  · simp only [nd, Fin.mk_one, E_one, Prod.fst_add, Prod.snd_add]
    push_cast
    module
  · simp only [nd, Fin.reduceFinMk, E_two, Prod.fst_add, Prod.snd_add, h]
    push_cast
    module
theorem ph_eq (θ δ : ℝ) (i j : Fin 3) : ph δ (i - j) = 2 * π * (inner ℝ (av (θ + δ) i) (dv θ j) - inner ℝ (av θ i) (dv θ j)) := by
  have h : ∀ β : ℝ, inner ℝ (av (θ + β) i) (dv θ j) = 2 / √3 * Real.cos (β + 2 * π * (((i - j : Fin 3).val : ℕ) : ℝ) / 3) := by
    intro β
    rw [av, real_inner_smul_left, dv, dv, inner_e_e]
    apply congrArg (2 / √3 * ·)
    have hc : ∀ i j : Fin 3, (i.val : ℤ) - j.val = ((i - j : Fin 3).val : ℤ) ∨ (i.val : ℤ) - j.val = ((i - j : Fin 3).val : ℤ) - 3 := by decide
    rcases hc i j with hij | hij
    · have h1 : (i.val : ℝ) - j.val = ((i - j : Fin 3).val : ℝ) := by exact_mod_cast hij
      rw [← h1]
      apply congrArg Real.cos
      ring
    · have h1 : (i.val : ℝ) - j.val = ((i - j : Fin 3).val : ℝ) - 3 := by exact_mod_cast hij
      rw [← Real.cos_add_two_pi]
      apply congrArg Real.cos
      linear_combination 2 * π / 3 * h1
  have h0 := h 0
  rw [add_zero, zero_add] at h0
  rw [h, h0, ph]
  ring
theorem rel_step (θ : ℝ) (o x : R2d) (δ : ℝ) (o' : R2d) (i j : Fin 3) (n : G) :
    rel θ o (θ + δ) o' i (nd θ x (n + E j)) = zt δ (i - j) * rel θ o (θ + δ) o' i (nd θ x n) := by
  have h : ∀ z, rel θ o (θ + δ) o' i z = cw (2 * π * (inner ℝ (av (θ + δ) i) (z - o') - inner ℝ (av θ i) (z - o))) := fun _ => rfl
  have h' : zt δ (i - j) = cw (ph δ (i - j)) := rfl
  rw [h, h, h', ← cw_add, nd_add, ph_eq θ, show nd θ x n + dv θ j - o' = (nd θ x n - o') + dv θ j by abel,
    show nd θ x n + dv θ j - o = (nd θ x n - o) + dv θ j by abel, inner_add_right, inner_add_right]
  congr 1
  ring
theorem dist_nd_step (θ : ℝ) (x : R2d) (n : G) (j : Fin 3) : dist (nd θ x (n + E j)) (nd θ x n) = 1 := by
  rw [nd_add, dist_eq_norm, add_sub_cancel_left, norm_dv]
theorem dist_nd_le {θ D : ℝ} (x : R2d) {n : G} (hn : n ∈ HX D) (hD : 0 ≤ D) : dist (nd θ x n) x ≤ 3 / 5 * D := by
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have h4 : dist (nd θ x n) x ^ 2 = (n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 := by
    rw [nd, dist_eq_norm, add_sub_cancel_left, dv0, dv1, norm_sq_eq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    linear_combination ((n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2 / 4 + (n.2 : ℝ) ^ 2 / 4 * (√3 * √3)) * Real.sin_sq_add_cos_sq θ +
      (n.2 : ℝ) ^ 2 / 4 * sqrt3_sq
  rw [h4]
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have a3 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  have a4 : 3 * ((n.1 : ℝ) ^ 2 - n.1 * n.2 + (n.2 : ℝ) ^ 2) ≤ D ^ 2 := by
    rcases le_total 0 ((2 * (n.1 : ℝ) - n.2) * (2 * n.2 - n.1)) with h | h
    · nlinarith
    · rcases le_total ((2 * (n.1 : ℝ) - n.2) ^ 2) ((2 * (n.2 : ℝ) - n.1) ^ 2) with h' | h'
      · nlinarith [sq_nonneg ((n.1 : ℝ) + n.2), abs_nonneg D]
      · nlinarith [sq_nonneg ((n.1 : ℝ) + n.2)]
  nlinarith [sq_nonneg D]
end
end E99Hoop.Lat.WB
end
