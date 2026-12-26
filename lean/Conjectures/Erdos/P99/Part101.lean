import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part095
import Conjectures.Erdos.P99.Part097
import Conjectures.Erdos.P99.Part099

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

section -- E99Hoop.LargeCell.Fill
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre polySucc isSide_polySucc)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
section
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n)
include h hn
theorem ph_edge_cover {a b : R2d} (he : s(Erdos99.toC a, Erdos99.toC b) ∈ Erdos99Lean.primeEdges A) {y : R2d} (hy : y ∈ segment ℝ a b) :
    ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set R2d) := by
  have key : ∀ a b : R2d, (a, b) ∈ innerDarts A → y ∈ segment ℝ a b → ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set R2d) := by
    intro a b hab hy
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hab
    exact ⟨X, hX, segment_subset_convexHull (Finset.mem_coe.2 hs.1) (Finset.mem_coe.2 hs.2.1) hy⟩
  have hcore := mem_core_of_primeEdge h he
  have hy' : y ∈ segment ℝ b a := by rwa [segment_symm]
  have mk : ∀ a b : R2d, a ∈ core A → b ∈ core A → (dist a b = 1 ∨ IsEdgeT A a b) → ¬ IsEdgeT A b a → (a, b) ∈ innerDarts A := by
    intro a b ha hb h1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, h1, h2⟩
  by_cases hba : IsEdgeT A b a
  · exact key b a (mk b a hcore.2 hcore.1 (Or.inr hba) (edgeT_asymm h hn hba)) hy'
  · refine key a b (mk a b hcore.1 hcore.2 ?_ hba) hy
    rcases (mk_mem_primeEdges h).1 he with h1 | h1 | h1
    · exact Or.inl h1.2.2
    · exact Or.inr h1
    · exact absurd h1 hba
theorem ph_cover {y : R2d} (hy : Erdos99.toC y ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set R2d) := by
  by_cases hd : Erdos99.toC y ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A)
  · rcases hd with hd | hd
    ·
      rw [coe_cVerts] at hd
      obtain ⟨a, ha, hay⟩ := hd
      have e := Erdos99.toC.injective hay
      subst e
      have ha' : a ∈ core A := Finset.mem_coe.1 ha
      obtain ⟨haA, b, hb, hab⟩ := Finset.mem_filter.1 ha'
      have hb' : b ∈ core A := Finset.mem_filter.2 ⟨hb, a, haA, by rw [dist_comm]; exact hab⟩
      exact ph_edge_cover h hn ((mk_mem_primeEdges h).2 (Or.inl ⟨ha', hb', hab⟩)) (left_mem_segment ℝ a b)
    · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hd
      induction e using Sym2.ind with
      | _ z w =>
        have hz : z = Erdos99.toC (Erdos99.toC.symm z) := (Erdos99.toC.apply_symm_apply z).symm
        have hw : w = Erdos99.toC (Erdos99.toC.symm w) := (Erdos99.toC.apply_symm_apply w).symm
        rw [hz, hw] at he hye
        refine ph_edge_cover h hn he ?_
        rw [EstablishedExternalResults.edgeSeg_mk] at hye
        obtain ⟨s, t, hs, ht, hst, e⟩ := hye
        refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
        rw [map_add, map_smul, map_smul]
        exact e
  · have hf : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ (Erdos99.toC y) ∈
        Erdos99Lean.primeFaces A := EstablishedExternalResults.mem_faces_iff.2 ⟨_, hd, rfl⟩
    have hyf := mem_connectedComponentIn (show Erdos99.toC y ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ from hd)
    have hsub := face_subset_interior h hf hyf hy
    have hb : Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99Lean.primeEdges A))ᶜ (Erdos99.toC y)) :=
      (((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset).subset hsub
    obtain ⟨X, hX, e, -⟩ := exists_cell_of_face h hf hb
    refine ⟨X, mem_cells.2 hX, ?_⟩
    rw [e] at hyf
    have h1 : Erdos99.toC y ∈ convexHull ℝ (Erdos99.toC '' (X : Set R2d)) := interior_subset hyf
    have h2 : Erdos99.toC '' convexHull ℝ (X : Set R2d) = convexHull ℝ (Erdos99.toC '' (X : Set R2d)) :=
      LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
    rw [← h2] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    rwa [← Erdos99.toC.injective hzy]
theorem ph_ball_cover {o : R2d} {r : ℝ} (hr : Metric.closedBall o r ⊆ convexHull ℝ (diamPoints A : Set R2d)) {y : R2d}
    (hy : y ∈ Metric.ball o r) : ∃ X ∈ cells A, y ∈ convexHull ℝ (X : Set R2d) := by
  refine ph_cover h hn ?_
  have h2 : Erdos99.toC '' convexHull ℝ (diamPoints A : Set R2d) = convexHull ℝ (Erdos99.toC '' (diamPoints A : Set R2d)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  rw [hull_cVerts_eq h, coe_cVerts, ← h2]
  have hopen : IsOpen (Erdos99.toC '' Metric.ball o r) := Erdos99.toC.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  refine interior_maximal ?_ hopen (Set.mem_image_of_mem _ hy)
  exact Set.image_mono (Metric.ball_subset_closedBall.trans hr)
end
theorem ph_support {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {o : R2d} {κ c D : ℝ}
    (hDe : D = Metric.diam (A : Set R2d)) (hD : 0 < D) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (hr : RimRound A o κ c)
    (hF : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * D) (hP : ∀ v ∈ A, ∀ w ∈ A, dist v w = D → ‖(v - o) + (w - o)‖ ≤ κ * (D / 2))
    {ν : R2d} (hν : ‖ν‖ = 1) : ∃ x ∈ diamPoints A, (1 - 3 * κ) * (D / 2) ≤ inner ℝ (x - o) ν := by
  have hconv := inConvexPosition_diamPoints h
  have h3 := three_le_diam h hn
  obtain ⟨x, hx, hmax⟩ := (diamPoints A).exists_max_image (fun x => (inner ℝ (x - o) ν : ℝ)) (Finset.card_pos.1 (by omega))
  refine ⟨x, hx, ?_⟩
  have hxo := (hr.corner x hx).1
  rw [← hDe] at hxo
  have hpos : 0 < ‖x - o‖ := by
    rw [← dist_eq_norm]
    nlinarith
  set t : R2d := ‖x - o‖⁻¹ • (x - o) with ht
  have htn : ‖t‖ = 1 := by rw [ht, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hdiff : ∀ v w : R2d, IsSide (diamPoints A) v w → x ∈ segment ℝ v w → |inner ℝ (sideDir v w) ν - inner ℝ (J t) ν| ≤ κ := by
    intro v w hs hxs
    have hE : IsEdgeT A v w := isSide_diamPoints_iff.1 hs
    have h1 := hr.dir v w hE (by rw [← hDe]; exact hF (v, w) (mem_edgesT.2 hE)) x hxs
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hν, mul_one]
  have s1 := isSide_polySucc hconv h3 hx
  obtain ⟨z, s2⟩ := exists_pred hconv h3 hx
  have d1 := abs_le.1 (hdiff _ _ s1 (left_mem_segment ℝ _ _))
  have d2 := abs_le.1 (hdiff _ _ s2 (right_mem_segment ℝ _ _))
  have g1 : inner ℝ (sideDir x (polySucc (diamPoints A) x)) ν ≤ 0 := by
    have := hmax _ s1.2.1
    unfold sideDir
    rw [real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [show polySucc (diamPoints A) x - x = (polySucc (diamPoints A) x - o) - (x - o) by abel, inner_sub_left]
    linarith
  have g2 : 0 ≤ inner ℝ (sideDir z x) ν := by
    have := hmax _ s2.1
    unfold sideDir
    rw [real_inner_smul_left]
    refine mul_nonneg (by positivity) ?_
    rw [show x - z = (x - o) - (z - o) by abel, inner_sub_left]
    linarith
  have hsplit : (inner ℝ t ν : ℝ) ^ 2 + inner ℝ (J t) ν ^ 2 = 1 := by
    have e1 : t 0 ^ 2 + t 1 ^ 2 = 1 := by rw [← norm_sq_eq, htn]; norm_num
    have e2 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by rw [← norm_sq_eq, hν]; norm_num
    rw [inner_J_left, inner_eq]
    unfold cross
    linear_combination (ν 0 ^ 2 + ν 1 ^ 2) * e1 + e2
  have hJ : (inner ℝ (J t) ν : ℝ) ^ 2 ≤ κ ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith [d1.1, d1.2, d2.1, d2.2]
  have hin : inner ℝ (x - o) ν = ‖x - o‖ * inner ℝ t ν := by
    rw [ht, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  obtain ⟨hxA, w, hw, hxw⟩ := (Erdos99Lean.mem_diamPoints A x).1 hx
  have hwT : w ∈ diamPoints A := (Erdos99Lean.mem_diamPoints A w).2 ⟨hw, x, hxA, by rw [dist_comm]; exact hxw⟩
  have hge : -(κ * (D / 2)) ≤ 2 * inner ℝ (x - o) ν := by
    have a1 := hmax w hwT
    have a2 := (abs_le.1 (abs_real_inner_le_norm ((x - o) + (w - o)) ν)).1
    have a3 := hP x hxA w hw (by rw [hDe]; exact hxw)
    rw [hν, mul_one, inner_add_left] at a2
    linarith
  rw [dist_eq_norm] at hxo
  have hκ2 : κ ^ 2 ≤ 1 / 100 := by nlinarith
  have hnn : 0 ≤ inner ℝ t ν := by
    by_contra hno
    push Not at hno
    have b1 : (inner ℝ t ν : ℝ) ≤ -(9 / 10) := by nlinarith
    rw [hin] at hge
    have b2 : ‖x - o‖ * inner ℝ t ν ≤ ‖x - o‖ * -(9 / 10) := mul_le_mul_of_nonneg_left b1 hpos.le
    nlinarith
  have hge1 : 1 - κ ≤ inner ℝ t ν := by nlinarith
  rw [hin]
  calc (1 - 3 * κ) * (D / 2) ≤ ((1 / 2 - κ) * D) * (1 - κ) := by nlinarith [mul_pos hκ0 hD]
    _ ≤ ‖x - o‖ * inner ℝ t ν := mul_le_mul hxo hge1 (by linarith) hpos.le
variable (S : LexSeq)
open LexSeq
theorem ph_disk_hull (hF : ShortSides S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in U, Metric.closedBall (S.o k) ((1 - ε) * S.R k) ⊆ convexHull ℝ (diamPoints (S.A k) : Set R2d) := by
  set κ : ℝ := min (ε / 3) (1 / 10) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ ε / 3 := min_le_left _ _
  obtain ⟨c, hc, hr⟩ := S.round hκ0
  filter_upwards [hr, S.partner hκ0, hF (2 * c) (by positivity)] with k h1 h2 h3
  have hR := S.R_pos k
  have hD : S.D k = 2 * S.R k := S.D_eq k
  refine closedBall_subset_of_support (fun ν hν => ?_)
  obtain ⟨x, hx, hx2⟩ := ph_support (S.lex k) (S.three k) (D := S.D k) rfl (by rw [hD]; positivity) hκ0 (min_le_right _ _) h1
    (fun p hp => by rw [hD]; linarith [h3 p hp]) (fun v hv w hw hd => by
      have := h2 v hv w hw hd
      rw [hD]
      linarith) hν
  refine ⟨x, hx, le_trans ?_ hx2⟩
  rw [hD]
  nlinarith
theorem ph_vol_ball (c : R2d) {r : ℝ} (hr : 0 ≤ r) : (MeasureTheory.volume (Metric.ball c r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal hr, mul_comm, Real.pi_pos.le]
theorem ph_total_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in U, ∑ Q ∈ S.rh k, rhombusArea Q ≤ (Real.pi + ε) * S.R k ^ 2 := by
  filter_upwards [S.R_ge (12 / ε), S.R_ge 1] with k h1 h2
  have hR := S.R_pos k
  have hD : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  have hne : (S.A k).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    rw [hno, Finset.coe_empty, Metric.diam_empty] at hD
    linarith
  have h3 := packing_le (lex_sep (S.lex k)) (S.lex k).1.2.1 hne
  rw [hD] at h3
  have h4 : 0 ≤ ((Erdos99Lean.rattlers (S.A k)).card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have h5 : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h6 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  have h7 : (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 ≤ (2 * S.R k + 2) ^ 2 := by gcongr; linarith
  have h8 : Real.pi * (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 ≤ Real.pi * (2 * S.R k + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h7 Real.pi_pos.le
  have hπ := Real.pi_lt_four
  rw [div_le_iff₀ hε] at h1
  have h9 : 12 * S.R k ≤ S.R k * ε * S.R k := mul_le_mul_of_nonneg_right h1 hR.le
  have h10 : Real.pi * (2 * S.R k + 1) ≤ 4 * (2 * S.R k + 1) := mul_le_mul_of_nonneg_right hπ.le (by linarith)
  have h11 : ∑ Q ∈ S.rh k, rhombusArea Q ≤ Real.pi * (2 * S.R k + 2) ^ 2 / 4 := by
    have : ∑ Q ∈ S.rh k, rhombusArea Q ≤ Real.pi * (2 * S.R k + 2 * (Real.sqrt 3)⁻¹) ^ 2 / 4 := by
      show ∑ Q ∈ Erdos99.rhombi (core (S.A k)), rhombusArea Q ≤ _
      linarith
    linarith
  nlinarith
theorem ph_vol_cell {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {X : Finset R2d} (hX : IsCell A X) :
    (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal ≤ 4 * (4 * (X.card : ℝ) ^ 2) := by
  have h3 := hX.three_le
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hc : (3 : ℝ) ≤ X.card := by exact_mod_cast h3
  have hsub : convexHull ℝ (X : Set R2d) ⊆ Metric.ball a (2 * X.card) := by
    refine convexHull_min (fun x hx => ?_) (convex_ball _ _)
    rw [Metric.mem_ball]
    have := hX.dist_corner_le_card h (Finset.mem_coe.1 hx) ha
    linarith
  refine (ENNReal.toReal_mono MeasureTheory.measure_ball_lt_top.ne (MeasureTheory.measure_mono hsub)).trans ?_
  rw [ph_vol_ball a (by positivity)]
  have hπ := Real.pi_lt_four
  have h4 : (0 : ℝ) ≤ (2 * (X.card : ℝ)) ^ 2 := by positivity
  nlinarith
theorem ph_fill (hF : ShortSides S) (hS : SmallCells S) {x : R2d} {s ε : ℝ} (hs : 0 < s) (hx : ‖x‖ + s < 1) (hε : 0 < ε) :
    ∀ᶠ k in U, (Real.pi * s ^ 2 - ε) * S.R k ^ 2 ≤ ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q := by
  filter_upwards [ph_disk_hull S hF (show 0 < 1 - (‖x‖ + s) by linarith), hS (ε / 560) (by positivity), S.R_ge (2 / ε)] with k h1 h2 h3
  have hR := S.R_pos k
  rw [div_le_iff₀ hε] at h3
  have hlex := S.lex k
  set b : R2d := S.o k + S.R k • x with hb
  have hsR : 0 ≤ s * S.R k := by positivity
  have hball : Metric.ball b (s * S.R k) ⊆ Metric.ball (S.o k) ((1 - (1 - (‖x‖ + s))) * S.R k) := by
    refine Metric.ball_subset_ball' ?_
    rw [hb, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    linarith
  let N := (cells (S.A k)).filter (fun X : Finset R2d => ∃ y ∈ Metric.ball b (s * S.R k), y ∈ convexHull ℝ (X : Set R2d))
  have hcov : Metric.ball b (s * S.R k) ⊆ ⋃ X ∈ N, convexHull ℝ (X : Set R2d) := by
    intro y hy
    obtain ⟨X, hX, hyX⟩ := ph_ball_cover hlex (S.three k) h1 (hball hy)
    exact Set.mem_iUnion₂.2 ⟨X, Finset.mem_filter.2 ⟨hX, y, hy, hyX⟩, hyX⟩
  have hfin : ∀ X ∈ N, MeasureTheory.volume (convexHull ℝ (X : Set R2d)) ≠ ⊤ := fun X _ =>
    (X.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
  have hvol : Real.pi * (s * S.R k) ^ 2 ≤ ∑ X ∈ N, (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal := by
    rw [← ph_vol_ball b hsR, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin)
      ((MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le _ _))
  have hsplit : N ⊆ (S.rh k).filter (S.phIn k x (s + ε)) ∪ excCells (S.A k) := by
    intro X hX
    obtain ⟨hXc, y, hy, hyX⟩ := Finset.mem_filter.1 hX
    rw [Finset.mem_union]
    by_cases hw : wt X = 0
    · left
      have hXr : X ∈ S.rh k := (mem_rhombi_iff hlex).2 ⟨hXc, hw⟩
      refine Finset.mem_filter.2 ⟨hXr, fun v hv => ?_⟩
      have hyv : y ∈ Metric.closedBall v 2 := by
        refine convexHull_min (fun w hw => ?_) (convex_closedBall v 2) hyX
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ph_diam S k hXr (Finset.mem_coe.1 hw) hv
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hyv
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have e : v - S.o k - S.R k • x = (v - y) + (y - b) := by rw [hb]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    · exact Or.inr (Finset.mem_filter.2 ⟨hXc, hw⟩)
  have hexc : ∑ X ∈ excCells (S.A k), (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal ≤ ε * S.R k ^ 2 := by
    have e1 : ∀ X ∈ excCells (S.A k), (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal ≤
        16 * (ε / 560 * S.R k) * X.card := by
      intro X hX
      have i1 := ph_vol_cell hlex (isCell_of_exc hX)
      have i2 := mul_le_mul_of_nonneg_right (h2 X hX) (Nat.cast_nonneg (α := ℝ) X.card)
      nlinarith
    refine (Finset.sum_le_sum e1).trans ?_
    rw [← Finset.mul_sum, ← S.card_exS_eq k]
    have i3 := mul_le_mul_of_nonneg_left (S.card_exS_le k) (show 0 ≤ 16 * (ε / 560 * S.R k) by positivity)
    refine i3.trans (le_of_eq ?_)
    ring
  have htot : ∑ X ∈ N, (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal ≤
      ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q + ε * S.R k ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => ENNReal.toReal_nonneg)).trans ?_
    have i4 := Finset.sum_union_inter (s₁ := (S.rh k).filter (S.phIn k x (s + ε))) (s₂ := excCells (S.A k))
      (f := fun X : Finset R2d => (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal)
    have i5 : 0 ≤ ∑ X ∈ (S.rh k).filter (S.phIn k x (s + ε)) ∩ excCells (S.A k),
        (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have i6 : ∑ Q ∈ (S.rh k).filter (S.phIn k x (s + ε)), rhombusArea Q =
        ∑ X ∈ (S.rh k).filter (S.phIn k x (s + ε)), (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal := rfl
    rw [i6]
    linarith
  have e2 : (Real.pi * s ^ 2 - ε) * S.R k ^ 2 = Real.pi * (s * S.R k) ^ 2 - ε * S.R k ^ 2 := by ring
  rw [e2]
  linarith
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Heavy
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
variable (S : LexSeq)
open LexSeq
theorem ph_card_tracks_le (k : ℕ) : ((Erdos99.tracks (core (S.A k))).card : ℝ) ≤ 42 * S.R k := by
  refine le_trans (Nat.cast_le.2 ?_) (S.card_st_le k)
  refine (Finset.card_le_card (fun T hT => ?_)).trans (Finset.card_image_le (s := S.st k) (f := stripEdges (core (S.A k))))
  obtain ⟨p, hp, -, h2⟩ := exists_strip_of_mem_tracks (S.sep k) (S.tri k) hT
  exact Finset.mem_image.2 ⟨p, S.mem_st.2 hp, ((h2 p).2 (Or.inl rfl)).2⟩
theorem ph_tdir {X : Finset R2d} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) {s : R2d × R2d} (hs : IsStrip X s) :
    Erdos99.tdir (stripEdges X s) = phDir s := by
  rw [Erdos99.tdir_eq (hs.stripEdges_mem hX htri) (ph_mem_stripEdges_dart (s := s) (i := 0) (Nat.zero_le _)), Erdos99.dir6_dv_mk]
  unfold phDir
  rw [← Erdos99.dir6_neg]
  congr 1
  exact neg_sub _ _
theorem ph_clusters {c : ℝ} (hc : 0 < c) : ∃ P : Finset ℂ, (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ η > 0, S.Negl (fun k =>
    (((S.st k).filter (fun s => c * S.R k ≤ S.len k s ∧ ∀ p ∈ P, η < ‖phDir s - p‖)).card : ℝ)) := by
  have H : ∀ k, ∃ Disc ⊆ Erdos99.tracks (core (S.A k)), ∃ Cs : Finset ℂ, (∀ c ∈ Cs, ‖c‖ = 1) ∧
      (Disc.card : ℝ) * ((√(S.R k))⁻¹ * (c * S.R k)) ≤ 40960 * Metric.diam (S.A k : Set R2d) ∧
      (Cs.card : ℝ) * (c * S.R k) ≤ 2 * (Erdos99.tracks (core (S.A k))).card ∧
      ∀ T ∈ Erdos99.tracks (core (S.A k)), T ∉ Disc → c * S.R k ≤ Erdos99.trackLength (core (S.A k)) T →
        ∃ c ∈ Cs, ‖Erdos99.tdir T - c‖ ≤ 2 * (√(S.R k))⁻¹ := by
    intro k
    have hR := S.R_pos k
    exact track_clustering_core (S.lex k) (card_core_le (S.lex k) (S.three k)) (by positivity) (by positivity)
  choose Disc hD Cs hC1 hC2 hC3 hC4 using H
  set M := ⌈84 / c⌉₊ with hM
  have hCM : ∀ k, (Cs k).card ≤ M := by
    intro k
    have hR := S.R_pos k
    have h1 := (hC3 k).trans (mul_le_mul_of_nonneg_left (ph_card_tracks_le S k) (by norm_num))
    have h2 : ((Cs k).card : ℝ) ≤ 84 / c := by
      rw [le_div_iff₀ hc]
      refine le_of_mul_le_mul_right ?_ hR
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  let f : ℕ → ℕ → ℂ := fun i k => (Cs k).toList.getD i 1
  have hf1 : ∀ i k, f i k ∈ Metric.sphere (0 : ℂ) 1 := by
    intro i k
    rw [mem_sphere_zero_iff_norm]
    show ‖(Cs k).toList.getD i 1‖ = 1
    rw [List.getD_eq_getElem?_getD]
    cases h : (Cs k).toList[i]? with
    | none => simp
    | some z =>
      rw [Option.getD_some]
      exact hC1 k z (Finset.mem_toList.1 (List.mem_of_getElem? h))
  have hf2 : ∀ k, ∀ z ∈ Cs k, ∃ i < M, f i k = z := by
    intro k z hz
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hz)
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.length_toList] at hi
      exact hi.trans_le (hCM k)
    · show (Cs k).toList.getD i 1 = z
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e]
  have hlim : ∀ i, ∃ a ∈ Metric.sphere (0 : ℂ) 1, Tendsto (f i) U (nhds a) := fun i =>
    exists_lim_U (isCompact_sphere _ _) (Eventually.of_forall (hf1 i))
  choose a ha1 ha2 using hlim
  refine ⟨(Finset.range M).image a, ?_, fun η hη ε hε => ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact mem_sphere_zero_iff_norm.1 (ha1 i)
  have h1 : ∀ᶠ k in U, ∀ i ∈ Finset.range M, ‖f i k - a i‖ < η / 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have := (Metric.tendsto_nhds.1 (ha2 i)) (η / 2) (by positivity)
    exact this.mono (fun k hk => by rwa [dist_eq_norm] at hk)
  filter_upwards [h1, S.R_ge ((4 / η) ^ 2), S.R_ge ((163840 / (c * ε)) ^ 2)] with k h1 h2 h3
  have hR := S.R_pos k
  have hsq : √(S.R k) ^ 2 = S.R k := Real.sq_sqrt hR.le
  have hs0 : 0 < √(S.R k) := Real.sqrt_pos.2 hR
  have h2' : 4 / η ≤ √(S.R k) := Real.le_sqrt_of_sq_le h2
  have h3' : 163840 / (c * ε) ≤ √(S.R k) := Real.le_sqrt_of_sq_le h3
  have h4 : 2 * (√(S.R k))⁻¹ ≤ η / 2 := by
    rw [div_le_iff₀ hη] at h2'
    rw [← div_eq_mul_inv, div_le_iff₀ hs0]
    linarith
  set B := (S.st k).filter (fun s => c * S.R k ≤ S.len k s ∧ ∀ p ∈ (Finset.range M).image a, η < ‖phDir s - p‖) with hB
  have hBD : ∀ s ∈ B, stripEdges (core (S.A k)) s ∈ Disc k := by
    intro s hs
    obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.1 hs
    have hst := S.mem_st.1 hs1
    by_contra hno
    have hT := hst.stripEdges_mem (S.sep k) (S.tri k)
    obtain ⟨z, hz, hz2⟩ := hC4 k _ hT hno (by
      rw [hst.stripEdges_eq (S.sep k) (S.tri k), hst.trackLength_trackOf (S.sep k) (S.tri k)]
      exact hs2)
    rw [ph_tdir (S.sep k) (S.tri k) hst] at hz2
    obtain ⟨i, hi, rfl⟩ := hf2 k z hz
    have h5 := h1 i (Finset.mem_range.2 hi)
    have h6 := hs3 (a i) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    have h7 := norm_sub_le_norm_sub_add_norm_sub (phDir s) (f i k) (a i)
    linarith
  have hcard : B.card ≤ 2 * (Disc k).card := by
    refine Finset.card_le_mul_card_image_of_maps_to hBD 2 (fun T hT => ?_)
    refine le_trans (Finset.card_le_card (fun s hs => ?_)) (card_strips_of_mem_tracks (S.sep k) (S.tri k) (hD k hT)).le
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have hst := S.mem_st.1 (Finset.mem_filter.1 hs1).1
    exact Finset.mem_filter.2 ⟨hst.mem, hst, hs2⟩
  have h8 : (B.card : ℝ) ≤ 2 * (Disc k).card := by exact_mod_cast hcard
  have h9 := hC2 k
  rw [show Metric.diam (S.A k : Set R2d) = 2 * S.R k from S.D_eq k] at h9
  have h10 : (√(S.R k))⁻¹ * (c * S.R k) = c * √(S.R k) := by
    nth_rewrite 2 [← hsq]
    field_simp
  rw [h10] at h9
  rw [div_le_iff₀ (by positivity)] at h3'
  have h11 : (B.card : ℝ) * (c * √(S.R k)) ≤ ε * S.R k * (c * √(S.R k)) := by
    calc (B.card : ℝ) * (c * √(S.R k)) ≤ 2 * (Disc k).card * (c * √(S.R k)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ 163840 * S.R k := by linarith
      _ ≤ √(S.R k) * (c * ε) * S.R k := mul_le_mul_of_nonneg_right h3' hR.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h11 (by positivity)
theorem ph_not_negl2 {f : ℕ → ℝ} (h : ¬ S.Negl2 f) : ∃ ε > 0, ∀ᶠ k in U, ε * S.R k ^ 2 < f k := by
  unfold LexSeq.Negl2 at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  have h1 : ¬ ∀ᶠ k in U, f k ≤ ε * S.R k ^ 2 := by
    rw [Filter.not_eventually]
    exact h.mono (fun k hk => not_le.2 hk)
  exact (not_eventually_U.1 h1).mono (fun k hk => not_le.1 hk)
theorem ph_negl2_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, S.Negl2 (f i)) :
    S.Negl2 (fun k => ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact negl2_of_linear (C := 0) (Eventually.of_forall fun k => by rw [zero_mul])
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem ph_negl_on {T : (k : ℕ) → Finset (R2d × R2d)} (hT : ∀ k, T k ⊆ S.st k) (h : S.Negl (fun k => ((T k).card : ℝ))) :
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q)).card : ℝ)) := by
  refine (h.mul_linear (C := 3) (by norm_num)).mono (Eventually.of_forall fun k => ?_)
  have h1 : (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) ⊆
      (T k).biUnion (fun s => (S.rh k).filter (phOn (core (S.A k)) s)) := by
    intro Q hQ
    obtain ⟨h1, s, h2, h3⟩ := Finset.mem_filter.1 hQ
    exact Finset.mem_biUnion.2 ⟨s, h2, Finset.mem_filter.2 ⟨h1, h3⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_le_card h1).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun s hs => ?_)
  have e : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
  rw [e]
  exact S.len_le (hT k hs)
theorem ph_mids_dist {X : Finset R2d} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) (p : R2d × R2d) (i n : ℕ)
    (h : i + n ≤ hopLen X p) : ‖mids X p (i + n) - mids X p i‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := (mids_step hX htri (show i + n < hopLen X p by omega)).1
    have h3 := norm_sub_le_norm_sub_add_norm_sub (mids X p (i + (n + 1))) (mids X p (i + n)) (mids X p i)
    rw [← add_assoc] at h3 ⊢
    push_cast
    linarith
theorem ph_index {k : ℕ} {s : R2d × R2d} (hs : s ∈ S.st k) {Q : Finset R2d} (hQ : phOn (core (S.A k)) s Q) {x : R2d} {δ r r' : ℝ}
    (hx : ‖x‖ ≤ r) (hin : S.phIn k x δ Q) (h0 : r' < ‖S.pl k s‖) (h1 : r' < ‖S.pl k (S.fin k s)‖) :
    ∃ i ≤ S.len k s, (r' - r - δ) * S.R k - 1 ≤ i ∧ (r' - r - δ) * S.R k - 1 ≤ (S.len k s : ℝ) - i ∧
      ‖mids (core (S.A k)) s i - (S.o k + S.R k • x)‖ ≤ δ * S.R k + 1 := by
  have hst := S.mem_st.1 hs
  have hR := S.R_pos k
  obtain ⟨i, hi, v, hv, h2⟩ := phOn_near (S.sep k) (S.tri k) hst hQ
  have h3 := hin v hv
  have h4 : ‖mids (core (S.A k)) s i - (S.o k + S.R k • x)‖ ≤ δ * S.R k + 1 := by
    have := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s i) v (S.o k + S.R k • x)
    rw [← sub_sub] at this
    rw [sub_sub v] at h3
    rw [sub_sub] at this
    linarith
  have h5 : ‖mids (core (S.A k)) s i - S.o k‖ ≤ δ * S.R k + 1 + r * S.R k := by
    have e : mids (core (S.A k)) s i - S.o k = (mids (core (S.A k)) s i - (S.o k + S.R k • x)) + S.R k • x := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add h4 ?_)
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hR.le
  have hplace : ∀ q : R2d × R2d, r' < ‖S.pl k q‖ → r' * S.R k ≤ ‖midpt q - S.o k‖ := by
    intro q hq
    have e : ‖S.pl k q‖ = ‖midpt q - S.o k‖ / S.R k := by
      show ‖(S.R k)⁻¹ • (midpt q - S.o k)‖ = _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
    rw [e, lt_div_iff₀ hR] at hq
    exact hq.le
  have h6 := hplace s h0
  have h7 := hplace _ h1
  have e0 : midpt s = mids (core (S.A k)) s 0 := rfl
  have e1 : midpt (S.fin k s) = mids (core (S.A k)) s (S.len k s) := by
    unfold mids LexSeq.len
    rw [hst.dart_hopLen]
    rfl
  have d0 := ph_mids_dist (S.sep k) (S.tri k) s 0 i (by omega)
  have d1 := ph_mids_dist (S.sep k) (S.tri k) s i (S.len k s - i) (by unfold LexSeq.len; omega)
  have hi' : i ≤ S.len k s := hi.le
  rw [zero_add] at d0
  rw [Nat.add_sub_cancel' hi', Nat.cast_sub hi'] at d1
  rw [e0] at h6
  rw [e1] at h7
  have t0 := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s 0) (mids (core (S.A k)) s i) (S.o k)
  have t1 := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s (S.len k s)) (mids (core (S.A k)) s i) (S.o k)
  rw [norm_sub_rev (mids (core (S.A k)) s 0) (mids (core (S.A k)) s i)] at t0
  refine ⟨i, hi', ?_, ?_, h4⟩ <;> linarith
def phGood (k : ℕ) (m r' : ℝ) (Q : Finset R2d) : Prop :=
  ¬ IsFlat m Q ∧ ∀ s ∈ S.st k, phOn (core (S.A k)) s Q → r' < ‖S.pl k s‖ ∧ r' < ‖S.pl k (S.fin k s)‖
theorem ph_pair {r : ℝ} (hr : r < 1) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, δ ≤ (1 - r) / 8 ∧ ∃ m > 0, ∃ R₀ : ℝ, ∀ k, R₀ ≤ S.R k →
    ∀ x : R2d, ‖x‖ ≤ r → ∀ Q₁ Q₂, S.phIn k x δ Q₁ → S.phIn k x δ Q₂ → phGood S k m ((1 + r) / 2) Q₁ → phGood S k m ((1 + r) / 2) Q₂ →
      ∀ s₁ ∈ S.st k, ∀ s₂ ∈ S.st k, phOn (core (S.A k)) s₁ Q₁ → phOn (core (S.A k)) s₂ Q₂ → κ ≤ ‖phDir s₁ - phDir s₂‖ →
      ∃ a ∈ S.st k, ∃ b ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ phOn (core (S.A k)) b Q₂ ∧
        ∃ Q, IsFlat (m / 2) Q ∧ phOn (core (S.A k)) a Q ∧ phOn (core (S.A k)) b Q := by
  obtain ⟨m, hm, hdirs⟩ := ph_dirs hκ
  set ρ : ℝ := (1 - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  refine ⟨min (m * ρ / 6400) (ρ / 4), by positivity, (min_le_right _ _).trans (by rw [hρ]; linarith), m, hm,
    max (40 / ρ) (6400 / (m * ρ)), ?_⟩
  intro k hRk x hx Q₁ Q₂ hi1 hi2 hg1 hg2 s₁ hs1 s₂ hs2 ho1 ho2 hκ'
  set δ : ℝ := min (m * ρ / 6400) (ρ / 4) with hδ
  have hδ1 : δ ≤ m * ρ / 6400 := min_le_left _ _
  have hδ2 : δ ≤ ρ / 4 := min_le_right _ _
  have hR := S.R_pos k
  have hR1 : 40 ≤ ρ * S.R k := by
    have := (le_max_left _ _).trans hRk
    rw [div_le_iff₀ hρ0] at this
    linarith
  have hR2 : 6400 ≤ m * ρ * S.R k := by
    have := (le_max_right _ _).trans hRk
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hX := S.sep k
  have ht := S.tri k
  obtain ⟨t₁, ht1, hot1, n1, n2, n3, -⟩ := phOn_other hX ht ho1
  obtain ⟨t₂, ht2, hot2, n1', n2', n3', -⟩ := phOn_other hX ht ho2
  have f1 : 1 / 2 - m ≤ |inner ℝ (edir s₁) (edir t₁)| := by
    by_contra hno
    push Not at hno
    exact hg1.1 (phOn_flat hX ht ho1 hot1 n3 hm.le hno)
  have f2 : 1 / 2 - m ≤ |inner ℝ (edir s₂) (edir t₂)| := by
    by_contra hno
    push Not at hno
    exact hg2.1 (phOn_flat hX ht ho2 hot2 n3' hm.le hno)
  obtain ⟨u, hu, w, hw, huw⟩ := hdirs _ _ _ _ n2 n3 n2' n3' n1 f1 n1' f2 hκ'
  obtain ⟨a, ha, hoa, hau⟩ : ∃ a ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ edir a = u := by
    rcases hu with rfl | rfl
    · exact ⟨s₁, hs1, ho1, rfl⟩
    · exact ⟨t₁, S.mem_st.2 ht1, hot1, rfl⟩
  obtain ⟨b, hb, hob, hbw⟩ : ∃ b ∈ S.st k, phOn (core (S.A k)) b Q₂ ∧ edir b = w := by
    rcases hw with rfl | rfl
    · exact ⟨s₂, hs2, ho2, rfl⟩
    · exact ⟨t₂, S.mem_st.2 ht2, hot2, rfl⟩
  subst hau hbw
  obtain ⟨i, hi, i1, i2, i3⟩ := ph_index S ha hoa hx hi1 (hg1.2 a ha hoa).1 (hg1.2 a ha hoa).2
  obtain ⟨j, hj, j1, j2, j3⟩ := ph_index S hb hob hx hi2 (hg2.2 b hb hob).1 (hg2.2 b hb hob).2
  have eρ : (1 + r) / 2 - r - δ = ρ - δ := by rw [hρ]; ring
  rw [eρ] at i1 i2 j1 j2
  set N := ⌊ρ * S.R k / 20⌋₊ with hN
  have hN1 : (N : ℝ) ≤ ρ * S.R k / 20 := Nat.floor_le (by positivity)
  have hN2 : ρ * S.R k / 20 < N + 1 := Nat.lt_floor_add_one _
  have hN3 : ρ * S.R k / 40 ≤ N := by linarith
  have hN4 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hδR : δ * S.R k ≤ ρ / 4 * S.R k := mul_le_mul_of_nonneg_right hδ2 hR.le
  have hδR' : δ * S.R k ≤ m * ρ / 6400 * S.R k := mul_le_mul_of_nonneg_right hδ1 hR.le
  have hfit : 7 * (N : ℝ) ≤ (ρ - δ) * S.R k - 1 := by
    rw [sub_mul]
    linarith
  have hd : ‖mids (core (S.A k)) a i - mids (core (S.A k)) b j‖ ≤ 2 * (δ * S.R k + 1) := by
    have := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) a i) (S.o k + S.R k • x) (mids (core (S.A k)) b j)
    rw [norm_sub_rev (S.o k + S.R k • x)] at this
    linarith
  have hdN : 2 * (δ * S.R k + 1) ≤ m * N / 40 := by
    have : m * (ρ * S.R k / 40) ≤ m * N := mul_le_mul_of_nonneg_left hN3 hm.le
    linarith
  have c1 : 7 * N ≤ i := by exact_mod_cast hfit.trans i1
  have c2 : i + 7 * N ≤ S.len k a := by
    have : (i : ℝ) + 7 * N ≤ S.len k a := by linarith
    exact_mod_cast this
  have c3 : 7 * N ≤ j := by exact_mod_cast hfit.trans j1
  have c4 : j + 7 * N ≤ S.len k b := by
    have : (j : ℝ) + 7 * N ≤ S.len k b := by linarith
    exact_mod_cast this
  obtain ⟨Q, q1, q2⟩ := ph_cross hX ht (S.mem_st.1 ha) (S.mem_st.1 hb) hm huw hN4 c1 c2 c3 c4 hd hdN
  exact ⟨a, ha, b, hb, hoa, hob, Q, phOn_flat hX ht q1 q2 (S.norm_edir hb) (by positivity) (by linarith), q1, q2⟩
theorem ph_count (k : ℕ) {Z₁ Z₂ F : Finset (Finset R2d)} (h1 : Z₁ ⊆ S.rh k) (h2 : Z₂ ⊆ S.rh k)
    (h : ∀ Q₁ ∈ Z₁, ∀ Q₂ ∈ Z₂, ∃ a ∈ S.st k, ∃ b ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ phOn (core (S.A k)) b Q₂ ∧
      ∃ Q ∈ F, phOn (core (S.A k)) a Q ∧ phOn (core (S.A k)) b Q) :
    (Z₁.card : ℝ) * Z₂.card ≤ F.card * (48 * S.R k) ^ 2 := by
  have hR := S.R_pos k
  let W : Finset R2d → Finset (Finset R2d) := fun Q => ((S.st k).filter (fun s => phOn (core (S.A k)) s Q)).biUnion
    (fun s => (S.rh k).filter (phOn (core (S.A k)) s))
  have hW : ∀ Q, ((W Q).card : ℝ) ≤ 48 * S.R k := by
    intro Q
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have h3 : ∀ s ∈ (S.st k).filter (fun s => phOn (core (S.A k)) s Q),
        (((S.rh k).filter (phOn (core (S.A k)) s)).card : ℝ) ≤ 3 * S.R k := by
      intro s hs
      have e : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
      rw [e]
      exact S.len_le (Finset.mem_filter.1 hs).1
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    have h4 : (((S.st k).filter (fun s => phOn (core (S.A k)) s Q)).card : ℝ) ≤ 16 := by
      exact_mod_cast ph_card_on_le (S.sep k) (S.tri k) (S.st k) (fun s hs => S.mem_st.1 hs) Q
    nlinarith
  have hsub : Z₁ ×ˢ Z₂ ⊆ F.biUnion (fun Q => W Q ×ˢ W Q) := by
    rintro ⟨Q₁, Q₂⟩ hQ
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 hQ
    obtain ⟨a, ha, b, hb, o1, o2, Q, hQF, o3, o4⟩ := h Q₁ m1 Q₂ m2
    refine Finset.mem_biUnion.2 ⟨Q, hQF, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, o3⟩, Finset.mem_filter.2 ⟨h1 m1, o1⟩⟩
    · exact Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, o4⟩, Finset.mem_filter.2 ⟨h2 m2, o2⟩⟩
  have h5 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_product] at h5
  have h6 : ((Z₁.card * Z₂.card : ℕ) : ℝ) ≤ ((∑ Q ∈ F, (W Q ×ˢ W Q).card : ℕ) : ℝ) := Nat.cast_le.2 h5
  rw [Nat.cast_mul, Nat.cast_sum] at h6
  refine h6.trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun Q _ => ?_)
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (hW Q) (hW Q) (Nat.cast_nonneg _) (by positivity)
theorem ph_bad {m r' : ℝ} (hm : 0 < m) (hr' : r' < 1) : S.Negl2 (fun k => (((S.rh k).filter (fun Q => ¬ phGood S k m r' Q)).card : ℝ)) := by
  let T : (k : ℕ) → Finset (R2d × R2d) := fun k => (S.st k).filter (fun p => ‖S.pl k p‖ ≤ r') ∪ (S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ r')
  have h1 : S.Negl (fun k => ((T k).card : ℝ)) :=
    ((S.inner_start hr').add (S.inner_end hr')).mono (Eventually.of_forall fun k => by exact_mod_cast Finset.card_union_le _ _)
  have h2 := ph_negl_on S (T := T) (fun k => Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) h1
  have h3 : S.Negl2 (fun k => (((S.rh k).filter (IsFlat m)).card : ℝ)) :=
    negl2_of_linear (Eventually.of_forall fun k => S.card_flat_le k hm)
  refine (h3.add h2).mono (Eventually.of_forall fun k => ?_)
  have hsub : (S.rh k).filter (fun Q => ¬ phGood S k m r' Q) ⊆
      (S.rh k).filter (IsFlat m) ∪ (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) := by
    intro Q hQ
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hQ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hf : IsFlat m Q
    · exact Or.inl ⟨q1, hf⟩
    · refine Or.inr ⟨q1, ?_⟩
      by_contra hno
      push Not at hno
      refine q2 ⟨hf, fun s hs ho => ?_⟩
      constructor
      · by_contra h
        exact hno s (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, not_lt.1 h⟩)) ho
      · by_contra h
        exact hno s (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, not_lt.1 h⟩)) ho
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
theorem ph_exclude {r : ℝ} (hr : r < 1) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, δ ≤ (1 - r) / 8 ∧ ∀ x : R2d, ‖x‖ ≤ r → ∀ p q : ℂ, κ ≤ ‖p - q‖ →
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ)) ∨
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)).card : ℝ)) := by
  obtain ⟨δ, hδ, hδ1, m, hm, R₀, H⟩ := ph_pair S hr (κ := κ / 3) (by positivity)
  refine ⟨δ, hδ, hδ1, fun x hx p q hpq => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  obtain ⟨ε₁, hε1, h1⟩ := ph_not_negl2 S h1
  obtain ⟨ε₂, hε2, h2⟩ := ph_not_negl2 S h2
  have hb := ph_bad S hm (show (1 + r) / 2 < 1 by linarith)
  set ε := min ε₁ ε₂ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have e1 : 2 * ε ≤ ε₁ := by rw [hε]; linarith [min_le_left ε₁ ε₂]
  have e2 : 2 * ε ≤ ε₂ := by rw [hε]; linarith [min_le_right ε₁ ε₂]
  obtain ⟨k, k1, k2, k3, k4, k5⟩ :=
    (h1.and (h2.and ((hb ε hε0).and ((S.R_ge R₀).and (S.R_ge (160 / m * 48 ^ 2 / ε ^ 2 + 1)))))).exists
  have hR := S.R_pos k
  have hR2 : 0 < S.R k ^ 2 := by positivity
  set Z₁ := (S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k p (κ / 3) Q)
  set Z₂ := (S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)
  set B := (S.rh k).filter (fun Q => ¬ phGood S k m ((1 + r) / 2) Q)
  have hcount := ph_count S k (Z₁ := Z₁ \ B) (Z₂ := Z₂ \ B) (F := (S.rh k).filter (IsFlat (m / 2)))
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (by
      intro Q₁ q1 Q₂ q2
      obtain ⟨q1, b1⟩ := Finset.mem_sdiff.1 q1
      obtain ⟨q2, b2⟩ := Finset.mem_sdiff.1 q2
      obtain ⟨r1, i1, s₁, hs1, o1, d1⟩ := Finset.mem_filter.1 q1
      obtain ⟨r2, i2, s₂, hs2, o2, d2⟩ := Finset.mem_filter.1 q2
      have g1 : phGood S k m ((1 + r) / 2) Q₁ := by
        by_contra h
        exact b1 (Finset.mem_filter.2 ⟨r1, h⟩)
      have g2 : phGood S k m ((1 + r) / 2) Q₂ := by
        by_contra h
        exact b2 (Finset.mem_filter.2 ⟨r2, h⟩)
      have hd : κ / 3 ≤ ‖phDir s₁ - phDir s₂‖ := by
        have t1 := norm_sub_le_norm_sub_add_norm_sub p (phDir s₁) q
        have t2 := norm_sub_le_norm_sub_add_norm_sub (phDir s₁) (phDir s₂) q
        rw [norm_sub_rev p (phDir s₁)] at t1
        linarith
      obtain ⟨a, ha, b, hb, oa, ob, Q, hf, oa', ob'⟩ := H k k4 x hx Q₁ Q₂ i1 i2 g1 g2 s₁ hs1 s₂ hs2 o1 o2 hd
      exact ⟨a, ha, b, hb, oa, ob, Q, Finset.mem_filter.2 ⟨oa'.mem_rhombi, hf⟩, oa', ob'⟩)
  have c1 : ε * S.R k ^ 2 ≤ ((Z₁ \ B).card : ℝ) := by
    have h3 : (Z₁.card : ℝ) ≤ (Z₁ \ B).card + B.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h4 : 2 * ε * S.R k ^ 2 ≤ ε₁ * S.R k ^ 2 := mul_le_mul_of_nonneg_right e1 hR2.le
    linarith
  have c2 : ε * S.R k ^ 2 ≤ ((Z₂ \ B).card : ℝ) := by
    have h3 : (Z₂.card : ℝ) ≤ (Z₂ \ B).card + B.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h4 : 2 * ε * S.R k ^ 2 ≤ ε₂ * S.R k ^ 2 := mul_le_mul_of_nonneg_right e2 hR2.le
    linarith
  have c3 : (((S.rh k).filter (IsFlat (m / 2))).card : ℝ) ≤ 160 / m * S.R k := by
    have := S.card_flat_le k (η := m / 2) (by positivity)
    rwa [show 80 / (m / 2) = 160 / m by field_simp; norm_num] at this
  have c4 : (ε * S.R k ^ 2) * (ε * S.R k ^ 2) ≤ 160 / m * S.R k * (48 * S.R k) ^ 2 :=
    (mul_le_mul c1 c2 (by positivity) (Nat.cast_nonneg _)).trans (hcount.trans (mul_le_mul_of_nonneg_right c3 (by positivity)))
  have c5 : 160 / m * 48 ^ 2 < S.R k * ε ^ 2 := by
    have : 160 / m * 48 ^ 2 / ε ^ 2 < S.R k := by linarith
    rwa [div_lt_iff₀ (by positivity)] at this
  have c6 : 160 / m * 48 ^ 2 * S.R k ^ 3 < S.R k * ε ^ 2 * S.R k ^ 3 := mul_lt_mul_of_pos_right c5 (by positivity)
  nlinarith
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.RimArc
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem det2_pos_of_isSide IsLexMinimalOptimum core diamPoints
  IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem eo_sub_apply (v w : R2d) (i : Fin 2) : (v - w) i = v i - w i := rfl
theorem eo_cs (c : ℝ) : Real.cos c * Real.cos c + Real.sin c * Real.sin c = 1 := by
  have := Real.sin_sq_add_cos_sq c
  linarith [sq (Real.sin c), sq (Real.cos c)]
theorem eo_inner_cross (v w : R2d) (c : ℝ) :
    inner ℝ w (e c) * cross v (e c) - inner ℝ v (e c) * cross w (e c) = cross v w := by
  simp only [inner_eq, cross, e_zero_coord, e_one_coord]
  linear_combination (v 0 * w 1 - v 1 * w 0) * eo_cs c
theorem eo_plucker (u z v w : R2d) : cross u z * cross v w = cross v z * cross u w - cross u v * cross w z := by
  simp only [cross]
  ring
theorem eo_cross_neg_right (v w : R2d) : cross v (-w) = -cross v w := by
  simp only [cross, PiLp.neg_apply]
  ring
theorem eo_abs_cross_le (v w : R2d) : |cross v w| ≤ ‖v‖ * ‖w‖ := abs_cross_le v w
section Exit
variable {X : Finset R2d} {o : R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
  (hpos : ∀ v w, IsSide X v w → 0 < cross (v - o) (w - o))
include hX h3 hpos
theorem eo_exists_exit (c : ℝ) (hne : ∃ v ∈ X, 0 < cross (v - o) (e c)) :
    ∃ v w, IsSide X v w ∧ 0 < cross (v - o) (e c) ∧ cross (w - o) (e c) ≤ 0 := by
  obtain ⟨v₀, hv₀, hg₀⟩ := hne
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (X.filter (fun v => 0 < cross (v - o) (e c)))
    (fun v => inner ℝ (v - o) (e c) / cross (v - o) (e c)) ⟨v₀, Finset.mem_filter.2 ⟨hv₀, hg₀⟩⟩
  obtain ⟨hvX, hv0⟩ := Finset.mem_filter.1 hv
  have hs := isSide_polySucc hX h3 hvX
  refine ⟨v, polySucc X v, hs, hv0, ?_⟩
  by_contra hw
  push Not at hw
  have h := hmax _ (Finset.mem_filter.2 ⟨hs.2.1, hw⟩)
  rw [div_le_div_iff₀ hw hv0] at h
  have := eo_inner_cross (v - o) (polySucc X v - o) c
  have := hpos _ _ hs
  linarith
theorem eo_exists_pos (c : ℝ) : ∃ v ∈ X, 0 < cross (v - o) (e c) := by
  by_contra hno
  push Not at hno
  obtain ⟨v₀, hv₀⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have hs₀ := isSide_polySucc hX h3 hv₀
  have hne : ∃ v ∈ X, 0 < cross (v - o) (e (c + Real.pi)) := by
    by_contra hno'
    push Not at hno'
    have h0 : ∀ v ∈ X, cross (v - o) (e c) = 0 := fun v hv => by
      have h1 := hno v hv
      have h2 := hno' v hv
      rw [e_add_pi, eo_cross_neg_right] at h2
      linarith
    have := eo_inner_cross (v₀ - o) (polySucc X v₀ - o) c
    rw [h0 _ hv₀, h0 _ hs₀.2.1] at this
    have := hpos _ _ hs₀
    linarith
  obtain ⟨v, w, hs, h1, h2⟩ := eo_exists_exit hX h3 hpos (c + Real.pi) hne
  rw [e_add_pi, eo_cross_neg_right] at h1 h2
  have hw0 : cross (w - o) (e c) = 0 := le_antisymm (hno w hs.2.1) (by linarith)
  have hs' := isSide_polySucc hX h3 hs.2.1
  have h4 := eo_inner_cross (v - o) (w - o) c
  have h5 := eo_inner_cross (w - o) (polySucc X w - o) c
  have h6 := hpos _ _ hs
  have h7 := hpos _ _ hs'
  have h8 := hno _ hs'.2.1
  rw [hw0] at h4 h5
  nlinarith
omit hpos h3 in
theorem eo_exit_unique (c : ℝ) {v w v' w' : R2d} (hs : IsSide X v w) (hs' : IsSide X v' w')
    (h1 : 0 < cross (v - o) (e c)) (h2 : cross (w - o) (e c) ≤ 0) (h1' : 0 < cross (v' - o) (e c)) (h2' : cross (w' - o) (e c) ≤ 0) :
    v = v' ∧ w = w' := by
  have key : (-cross (w' - o) (e c) * Erdos99.det2 (w - v) (v' - v) + cross (v' - o) (e c) * Erdos99.det2 (w - v) (w' - v)) +
      (-cross (w - o) (e c) * Erdos99.det2 (w' - v') (v - v') + cross (v - o) (e c) * Erdos99.det2 (w' - v') (w - v')) = 0 := by
    simp only [cross, Erdos99.det2, eo_sub_apply]
    ring
  have a1 := hs.2.2.2 v' hs'.1
  have a2 := hs.2.2.2 w' hs'.2.1
  have a3 := hs'.2.2.2 v hs.1
  have b1 := mul_nonneg (neg_nonneg.2 h2') a1
  have b2 := mul_nonneg h1'.le a2
  have b3 := mul_nonneg (neg_nonneg.2 h2) a3
  have b4 := mul_nonneg h1.le (hs'.2.2.2 w hs.2.1)
  have hw : w' = w := by
    by_contra hne
    have hne' : w' ≠ v := by
      rintro rfl
      linarith
    have := mul_pos h1' (det2_pos_of_isSide hX hs hs'.2.1 hne' hne)
    linarith
  subst hw
  exact ⟨hs.pred_unique hX hs', rfl⟩
end Exit
theorem eo_exit_near {c κ : ℝ} {v w : R2d} (hv : |‖v‖ - 1| ≤ κ) (hd : ‖w - v‖ ≤ κ)
    (h1 : 0 < cross v (e c)) (h2 : cross w (e c) ≤ 0) (h : 0 < cross v w) : ‖v - e c‖ ≤ 3 * κ ∧ ‖w - e c‖ ≤ 4 * κ := by
  have hg : 0 < cross v (e c) - cross w (e c) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = cross v (e c) / (cross v (e c) - cross w (e c)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg h1.le hg.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hg]
    linarith
  have htg : t * (cross v (e c) - cross w (e c)) = cross v (e c) := by
    rw [ht, div_mul_cancel₀ _ hg.ne']
  obtain ⟨x, hx⟩ : ∃ x, x = v + t • (w - v) := ⟨_, rfl⟩
  have hxc : cross x (e c) = 0 := by
    have : cross x (e c) = cross v (e c) - t * (cross v (e c) - cross w (e c)) := by
      rw [hx]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul]
      ring
    rw [this, htg, sub_self]
  have hs : inner ℝ x (e c) * (cross v (e c) - cross w (e c)) = cross v w := by
    rw [← eo_inner_cross v w c]
    have : inner ℝ x (e c) = inner ℝ v (e c) + t * (inner ℝ w (e c) - inner ℝ v (e c)) := by
      rw [hx]
      simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul]
      ring
    rw [this]
    linear_combination (inner ℝ w (e c) - inner ℝ v (e c)) * htg
  have hs0 : 0 < inner ℝ x (e c) := by
    by_contra hn
    push Not at hn
    nlinarith
  have hxe : x = inner ℝ x (e c) • e c := by
    have h0 : x 0 * Real.sin c - x 1 * Real.cos c = 0 := by simpa [cross] using hxc
    apply ext2
    · simp only [inner_eq, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
      linear_combination Real.sin c * h0 - x 0 * eo_cs c
    · simp only [inner_eq, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
      linear_combination -Real.cos c * h0 - x 1 * eo_cs c
  have hnx : ‖x‖ = inner ℝ x (e c) := by
    conv_lhs => rw [hxe]
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have hxv : ‖x - v‖ ≤ κ := by
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hd
  have hxe' : ‖x - e c‖ = |‖x‖ - 1| := by
    have : x - e c = (‖x‖ - 1) • e c := by
      rw [sub_smul, one_smul, hnx, ← hxe]
    rw [this, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  have h5 : |‖x‖ - ‖v‖| ≤ κ := (abs_norm_sub_norm_le x v).trans hxv
  have h6 : ‖x - e c‖ ≤ 2 * κ := by
    rw [hxe']
    rw [abs_le] at *
    constructor <;> linarith [h5.1, h5.2, hv.1, hv.2]
  have h7 : ‖v - e c‖ ≤ 3 * κ := by
    have : v - e c = (x - e c) - (x - v) := by abel
    rw [this]
    linarith [norm_sub_le (x - e c) (x - v)]
  refine ⟨h7, ?_⟩
  have : w - e c = (v - e c) + (w - v) := by abel
  rw [this]
  linarith [norm_add_le (v - e c) (w - v)]
theorem eo_cone_pos {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 < cross (e a) (e b) := by
  rw [cross_e_e]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
theorem eo_leave {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w : R2d} (h : 0 < cross v w) (hv : v ∈ cone a b) (hw : w ∉ cone a b) :
    cross w (e b) ≤ 0 := by
  by_contra hn
  push Not at hn
  have h1 : cross (e a) w < 0 := by
    by_contra h2
    push Not at h2
    exact hw ⟨h2, hn⟩
  have := eo_plucker (e a) (e b) v w
  nlinarith [mul_pos hS h, mul_nonneg hv.1 hn.le, mul_pos hv.2 (neg_pos.2 h1)]
theorem eo_enter {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w : R2d} (h : 0 < cross v w) (hv : v ∉ cone a b) (hw : w ∈ cone a b) :
    0 < cross v (e a) ∧ cross w (e a) ≤ 0 := by
  refine ⟨?_, by rw [cross_swap (e a) w]; linarith [hw.1]⟩
  rw [cross_swap (e a) v]
  by_contra hn
  have h1 : 0 ≤ cross (e a) v := by linarith
  have h2 : cross v (e b) ≤ 0 := by
    by_contra h2
    push Not at h2
    exact hv ⟨h1, h2⟩
  have := eo_plucker (e a) (e b) v w
  nlinarith [mul_pos hS h, mul_nonneg h1 hw.2.le, mul_nonneg (neg_nonneg.2 h2) hw.1]
theorem eo_ind_mem {K : Set R2d} {y : R2d} (h : y ∈ K) : ind K y = 1 := if_pos h
theorem eo_ind_not_mem {K : Set R2d} {y : R2d} (h : y ∉ K) : ind K y = 0 := if_neg h
theorem eo_ind_const {a b : ℝ} (hS : 0 < cross (e a) (e b)) {v w m : R2d} (h : 0 < cross v w) (hm : m = (1 / 2 : ℝ) • (v + w))
    (h1 : ¬ (0 < cross v (e b) ∧ cross w (e b) ≤ 0)) (h2 : ¬ (0 < cross v (e a) ∧ cross w (e a) ≤ 0)) :
    ind (cone a b) w = ind (cone a b) v ∧ ind (cone a b) m = ind (cone a b) v := by
  have hvm : 0 < cross v m := by
    have : cross v m = 1 / 2 * cross v w := by
      rw [hm, cross_smul_right, cross_add_right, cross_self, zero_add]
    rw [this]
    linarith
  have hmc : ∀ c, cross m (e c) = 1 / 2 * (cross v (e c) + cross w (e c)) := fun c => by
    rw [hm, cross_smul_left, cross_add_left]
  by_cases hv : v ∈ cone a b
  · have hw : w ∈ cone a b := by
      by_contra hw
      exact h1 ⟨hv.2, eo_leave hS h hv hw⟩
    have hm' : m ∈ cone a b := by
      by_contra hw
      have := eo_leave hS hvm hv hw
      rw [hmc] at this
      exact h1 ⟨hv.2, by linarith [hv.2]⟩
    rw [eo_ind_mem hv, eo_ind_mem hw, eo_ind_mem hm']
    exact ⟨rfl, rfl⟩
  · have hw : w ∉ cone a b := fun hw => h2 (eo_enter hS h hv hw)
    have hm' : m ∉ cone a b := fun hw => by
      have := eo_enter hS hvm hv hw
      rw [hmc] at this
      exact h2 ⟨this.1, by linarith [this.1, this.2]⟩
    rw [eo_ind_not_mem hv, eo_ind_not_mem hw, eo_ind_not_mem hm']
    exact ⟨rfl, rfl⟩
theorem eo_norm_ind_smul_le (K : Set R2d) (y v : R2d) : ‖ind K y • v‖ ≤ ‖v‖ := by
  unfold ind
  split_ifs
  · rw [one_smul]
  · rw [zero_smul, norm_zero]
    exact norm_nonneg _
theorem eo_arc {X : Finset R2d} {o : R2d} {R κ a b : ℝ} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hR : 0 < R)
    (hpos : ∀ v w, IsSide X v w → 0 < cross (v - o) (w - o)) (hrim : ∀ v ∈ X, |‖R⁻¹ • (v - o)‖ - 1| ≤ κ)
    (hsh : ∀ v w, IsSide X v w → dist v w ≤ κ * R) (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hκ : 4 * κ < cross (e a) (e b)) :
    ‖R⁻¹ • ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p - (e b - e a)‖ ≤ 9 * κ := by
  have hS := eo_cone_pos hab hb
  obtain ⟨y, hy⟩ : ∃ y : R2d → R2d, ∀ v, y v = R⁻¹ • (v - o) := ⟨_, fun _ => rfl⟩
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hyc : ∀ v c, cross (y v) (e c) = R⁻¹ * cross (v - o) (e c) := fun v c => by rw [hy, cross_smul_left]
  have hyp : ∀ v c, 0 < cross (v - o) (e c) ↔ 0 < cross (y v) (e c) := fun v c => by rw [hyc, mul_pos_iff_of_pos_left hRi]
  have hyn : ∀ v c, cross (v - o) (e c) ≤ 0 ↔ cross (y v) (e c) ≤ 0 := fun v c => by
    rw [← not_lt, ← not_lt, hyp]
  have hypos : ∀ v w, IsSide X v w → 0 < cross (y v) (y w) := fun v w hs => by
    rw [hy, hy, cross_smul_left, cross_smul_right]
    exact mul_pos hRi (mul_pos hRi (hpos v w hs))
  have hyd : ∀ v w, IsSide X v w → ‖y w - y v‖ ≤ κ := fun v w hs => by
    rw [hy, hy, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRi, ← dist_eq_norm, dist_comm,
      inv_mul_le_iff₀ hR, mul_comm]
    exact hsh v w hs
  have hyr : ∀ v ∈ X, |‖y v‖ - 1| ≤ κ := fun v hv => by rw [hy]; exact hrim v hv
  have hpl : ∀ p : R2d × R2d, place o R p = (1 / 2 : ℝ) • (y p.1 + y p.2) := fun p => by
    rw [hy, hy, ← smul_add, smul_comm]
    unfold place midpt
    congr 1
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, eo_sub_apply, smul_eq_mul] <;> ring
  have hed : ∀ p : R2d × R2d, R⁻¹ • edir p = y p.2 - y p.1 := fun p => by
    rw [hy, hy, ← smul_sub, sub_sub_sub_cancel_right]
    rfl
  obtain ⟨vb, wb, hsb, hb1, hb2⟩ := eo_exists_exit hX h3 hpos b (eo_exists_pos hX h3 hpos b)
  obtain ⟨va, wa, hsa, ha1, ha2⟩ := eo_exists_exit hX h3 hpos a (eo_exists_pos hX h3 hpos a)
  obtain ⟨nb1, nb2⟩ := eo_exit_near (hyr _ hsb.1) (hyd _ _ hsb) ((hyp _ _).1 hb1) ((hyn _ _).1 hb2) (hypos _ _ hsb)
  obtain ⟨na1, na2⟩ := eo_exit_near (hyr _ hsa.1) (hyd _ _ hsa) ((hyp _ _).1 ha1) ((hyn _ _).1 ha2) (hypos _ _ hsa)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hyr _ hsa.1)
  have ib1 : y vb ∈ cone a b := by
    refine ⟨?_, (hyp _ _).1 hb1⟩
    have h1 : cross (e a) (y vb) = cross (e a) (e b) + cross (e a) (y vb - e b) := by
      rw [← cross_add_right, add_sub_cancel]
    have h2 := abs_le.1 (eo_abs_cross_le (e a) (y vb - e b))
    rw [norm_e, one_mul] at h2
    linarith [h2.1]
  have ib2 : y wb ∉ cone a b := fun h => absurd h.2 (not_lt.2 ((hyn _ _).1 hb2))
  have ia1 : y va ∉ cone a b := fun h => by
    have h1 := h.1
    have h2 := (hyp _ _).1 ha1
    rw [cross_swap] at h1
    linarith
  have ia2 : y wa ∈ cone a b := by
    refine ⟨by rw [cross_swap]; linarith [(hyn _ _).1 ha2], ?_⟩
    have h1 : cross (y wa) (e b) = cross (e a) (e b) + cross (y wa - e a) (e b) := by
      rw [← cross_add_left, add_sub_cancel]
    have h2 := abs_le.1 (eo_abs_cross_le (y wa - e a) (e b))
    rw [norm_e, mul_one] at h2
    linarith [h2.1]
  have hne : (vb, wb) ≠ (va, wa) := fun h => by
    have h1 : vb = va := congrArg Prod.fst h
    exact ia1 (h1 ▸ ib1)
  have htel : ∑ p ∈ ccwSides X, (ind (cone a b) (y p.2) • y p.2 - ind (cone a b) (y p.1) • y p.1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_fst hX h3 (fun v => ind (cone a b) (y v) • y v),
      sum_snd hX h3 (fun v => ind (cone a b) (y v) • y v), sub_self]
  have hsum : R⁻¹ • ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p =
      ∑ p ∈ ccwSides X, (ind (cone a b) (place o R p) • (y p.2 - y p.1) -
        (ind (cone a b) (y p.2) • y p.2 - ind (cone a b) (y p.1) • y p.1)) := by
    rw [Finset.sum_sub_distrib, htel, sub_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [smul_comm, hed])
  rw [hsum, Finset.sum_eq_add_of_mem (vb, wb) (va, wa) (mem_ccwSides.2 hsb) (mem_ccwSides.2 hsa) hne]
  · show ‖(ind (cone a b) (place o R (vb, wb)) • (y wb - y vb) - (ind (cone a b) (y wb) • y wb - ind (cone a b) (y vb) • y vb)) +
      (ind (cone a b) (place o R (va, wa)) • (y wa - y va) - (ind (cone a b) (y wa) • y wa - ind (cone a b) (y va) • y va)) -
      (e b - e a)‖ ≤ 9 * κ
    rw [eo_ind_mem ib1, eo_ind_not_mem ib2, eo_ind_not_mem ia1, eo_ind_mem ia2, one_smul, one_smul, zero_smul, zero_smul, zero_sub,
      sub_neg_eq_add, sub_zero]
    have n1 := (eo_norm_ind_smul_le (cone a b) (place o R (vb, wb)) (y wb - y vb)).trans (hyd _ _ hsb)
    have n2 := (eo_norm_ind_smul_le (cone a b) (place o R (va, wa)) (y wa - y va)).trans (hyd _ _ hsa)
    generalize ind (cone a b) (place o R (vb, wb)) • (y wb - y vb) = z1 at *
    generalize ind (cone a b) (place o R (va, wa)) • (y wa - y va) = z2 at *
    have : z1 + y vb + (z2 - y wa) - (e b - e a) = z1 + z2 + ((y vb - e b) - (y wa - e a)) := by abel
    rw [this]
    linarith [norm_add_le (z1 + z2) ((y vb - e b) - (y wa - e a)), norm_add_le z1 z2, norm_sub_le (y vb - e b) (y wa - e a)]
  · rintro ⟨v, w⟩ hp ⟨hpb, hpa⟩
    have hs : IsSide X v w := mem_ccwSides.1 hp
    obtain ⟨h1, h2⟩ := eo_ind_const hS (hypos _ _ hs) (hpl (v, w))
      (fun h => hpb (by
        obtain ⟨r1, r2⟩ := eo_exit_unique hX b hs hsb ((hyp _ _).2 h.1) ((hyn _ _).2 h.2) hb1 hb2
        rw [r1, r2]))
      (fun h => hpa (by
        obtain ⟨r1, r2⟩ := eo_exit_unique hX a hs hsa ((hyp _ _).2 h.1) ((hyn _ _).2 h.2) ha1 ha2
        rw [r1, r2]))
    show ind (cone a b) (place o R (v, w)) • (y w - y v) - (ind (cone a b) (y w) • y w - ind (cone a b) (y v) • y v) = 0
    rw [h1, h2, smul_sub, sub_self]
theorem eo_cross_pos {A : Finset R2d} {o : R2d} {κ c : ℝ} (hr : RimRound A o κ c) (hκ : κ < 1) {v w : R2d} (hs : IsEdgeT A v w)
    (hd : dist v w ≤ c * Metric.diam (A : Set R2d)) (hv : v ≠ o) : 0 < cross (v - o) (w - o) := by
  have h1 := hr.dir v w hs hd v (left_mem_segment ℝ v w)
  have hne : v ≠ w := hs.2.2.1
  have hn : 0 < ‖v - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hu : ‖‖v - o‖⁻¹ • (v - o)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 : cross (v - o) (w - o) = ‖v - o‖ * (dist v w * cross (‖v - o‖⁻¹ • (v - o)) (sideDir v w)) := by
    rw [← cross_smul_right, dist_smul_sideDir hne, ← cross_smul_left, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    simp only [cross, eo_sub_apply]
    ring
  rw [h2]
  refine mul_pos hn (mul_pos (dist_pos.2 hne) ?_)
  rw [← inner_J_left]
  have h3 := @norm_sub_sq_real _ _ _ (sideDir v w) (J (‖v - o‖⁻¹ • (v - o)))
  rw [norm_J, hu, norm_sideDir hne, real_inner_comm] at h3
  have h4 : ‖sideDir v w - J (‖v - o‖⁻¹ • (v - o))‖ ^ 2 < 1 := by
    have := norm_nonneg (sideDir v w - J (‖v - o‖⁻¹ • (v - o)))
    nlinarith
  linarith
theorem eo_side_mem {A : Finset R2d} {v w : R2d} (hs : IsSide (diamPoints A) v w) : (v, w) ∈ edgesT A :=
  (ccwSides_diamPoints (A := A)) ▸ (mem_ccwSides (p := (v, w))).2 hs
theorem eo_rim_norm {o v : R2d} {R κ : ℝ} (hR : 0 < R) (h1 : (1 - κ) * R ≤ dist v o) (h2 : dist v o ≤ (1 + κ) * R) :
    |‖R⁻¹ • (v - o)‖ - 1| ≤ κ := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, abs_le]
  have h3 : 1 - κ ≤ R⁻¹ * dist v o := by
    rw [le_inv_mul_iff₀ hR]
    linarith
  have h4 : R⁻¹ * dist v o ≤ 1 + κ := by
    rw [inv_mul_le_iff₀ hR]
    linarith
  constructor <;> linarith
theorem eo_side_pos {A : Finset R2d} {o : R2d} {R κ c : ℝ} (hR : 0 < R)
    (hD : Metric.diam (A : Set R2d) = 2 * R) (hκ1 : κ < 1) (hc : 0 < c) (hr : RimRound A o κ c) {v w : R2d}
    (hs : IsEdgeT A v w) (h1 : (1 - κ) * R ≤ dist v o) (h2 : dist v w ≤ c * R) : 0 < cross (v - o) (w - o) := by
  have h3 : dist v w ≤ c * Metric.diam (A : Set R2d) := by
    rw [hD]
    linarith [mul_pos hc hR]
  have h4 : v ≠ o := by
    intro h0
    rw [h0, dist_self] at h1
    linarith [mul_pos (sub_pos.2 hκ1) hR]
  exact eo_cross_pos hr hκ1 hs h3 h4
theorem eo_arc_F {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {o : R2d} {R κ c a b : ℝ} (hR : 0 < R)
    (hD : Metric.diam (A : Set R2d) = 2 * R) (hκ1 : κ < 1) (hc : 0 < c) (hr : RimRound A o κ c)
    (hco : ∀ v ∈ diamPoints A, (1 - κ) * R ≤ dist v o ∧ dist v o ≤ (1 + κ) * R)
    (hs1 : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ κ * R) (hs2 : ∀ p ∈ edgesT A, dist p.1 p.2 ≤ c * R)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hκ : 4 * κ < cross (e a) (e b)) :
    ‖R⁻¹ • ∑ p ∈ edgesT A, ind (cone a b) (place o R p) • edir p - (e b - e a)‖ ≤ 9 * κ := by
  have hrim : ∀ v ∈ diamPoints A, |‖R⁻¹ • (v - o)‖ - 1| ≤ κ := fun v hv => eo_rim_norm hR (hco v hv).1 (hco v hv).2
  have hpos : ∀ v w, IsSide (diamPoints A) v w → 0 < cross (v - o) (w - o) := fun v w hs =>
    eo_side_pos hR hD hκ1 hc hr (isSide_diamPoints_iff.1 hs) (hco v hs.1).1 (hs2 (v, w) (eo_side_mem hs))
  have hsh : ∀ v w, IsSide (diamPoints A) v w → dist v w ≤ κ * R := fun v w hs => hs1 (v, w) (eo_side_mem hs)
  rw [← ccwSides_diamPoints]
  exact eo_arc (inConvexPosition_diamPoints h) (three_le_diam h hn) hR hpos hrim hsh hab hb hκ
theorem eo_rimArc (S : LexSeq) (hF : ShortSides S) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    Tendsto (fun k => (S.R k)⁻¹ • ∑ p ∈ edgesT (S.A k), ind (cone a b) (S.pl k p) • edir p) U (nhds (e b - e a)) := by
  have hS := eo_cone_pos hab hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ > 0, κ ≤ ε / 10 ∧ κ ≤ cross (e a) (e b) / 5 ∧ κ ≤ 1 / 2 :=
    ⟨min (min (ε / 10) (cross (e a) (e b) / 5)) (1 / 2), lt_min (lt_min (by linarith) (by linarith)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨c, hc, hround⟩ := S.round hκ0
  filter_upwards [hround, S.corner hκ0, hF κ hκ0, hF c hc] with k hr hco hs1 hs2
  have h := eo_arc_F (S.lex k) (S.three k) (S.R_pos k) (S.D_eq k) (by linarith) hc hr hco hs1 hs2 hab hb (by linarith)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h (by linarith)
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.Main
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem cutLemma : CutLemma := by
  obtain ⟨C₀, h0, H0⟩ := exists_goodLevel
  obtain ⟨C₁, h1, H1⟩ := Cut.GoodLevel.edges
  obtain ⟨C₂, h2, H2⟩ := Cut.GoodLevel.entries
  obtain ⟨C₃, h3, H3⟩ := Cut.GoodLevel.cover
  obtain ⟨C₄, h4, H4⟩ := Cut.GoodLevel.below
  refine ⟨(C₁ + C₂ + C₃ + C₄) * (C₀ + 1), fun Y 𝒯 hs hd z₀ φ ℓ ca cb σ m θ o hℓ hcab hσ0 hσ1 hm hclean hfit => ?_⟩
  obtain ⟨c, hc1, hc2, B, hB, hG⟩ := H0 Y 𝒯 hs hd z₀ φ ℓ ca cb σ m θ o hℓ hcab hσ0 hσ1 hm hclean hfit
  refine ⟨c, hc1, hc2, ?_⟩
  set Q : Cut := ⟨θ, o, z₀, φ, ℓ, σ, c⟩ with hQ
  set μ := m / (cb - ca) with hμ
  have hμ0 : 0 ≤ μ := div_nonneg hm (by linarith)
  have hs0 : 0 ≤ σ * ℓ := mul_nonneg hσ0 (by linarith)
  have hE : ∀ D : ℝ, 0 ≤ D → D ≤ C₁ + C₂ + C₃ + C₄ → D * (σ * ℓ + B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * (C₀ + 1) * (σ * ℓ + μ + 1) := by
    intro D hD0 hD
    have e1 : σ * ℓ + B.card + 1 ≤ (C₀ + 1) * (σ * ℓ + μ + 1) := by
      nlinarith [mul_nonneg h0 hs0]
    calc D * (σ * ℓ + B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * ((C₀ + 1) * (σ * ℓ + μ + 1)) :=
          mul_le_mul hD e1 (by positivity) (by linarith)
      _ = _ := by ring
  obtain ⟨z, n, hz, -, hcomp⟩ := Q.exists_topPath hℓ
  obtain ⟨I, g, hI, hg, hIg, hn, hlow⟩ := H1 Q Y 𝒯 B hG z n hz hcomp fun j hj => hz.right hj
  have hE1 : C₁ * (B.card + 1) ≤ (C₁ + C₂ + C₃ + C₄) * (C₀ + 1) * (σ * ℓ + μ + 1) := by
    refine le_trans ?_ (hE C₁ h1 (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) h1
  refine ⟨⟨z, n, hz, I, g, hI, hg, hIg, hn.trans hE1, hlow.trans hE1⟩, fun d hskew hgen => ?_, ?_, ?_⟩
  · classical
    refine (H2 Q Y 𝒯 B hG d hskew hgen _ _ (fun v hv => ?_) (fun v hv => ?_)).trans (add_le_add_right (hE C₂ h2 (by linarith)) _)
    · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      exact ⟨hv2, (IsDelaunay.mem_ent.1 hv1).2⟩
    · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      exact ⟨hv2, (IsDelaunay.mem_ent.1 hv1).2⟩
  · exact (H3 Q Y 𝒯 B hG).trans (hE C₃ h3 (by linarith))
  · exact (H4 Q Y 𝒯 B hG).trans (hE C₄ h4 (by linarith))
end
end E99Hoop
end

section -- E99Hoop.ShortRun.LongStrip
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d}
def StripAt (b σ₀ : ℝ) : Prop :=
  ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ), 0 < κ → κ < 1 / 4 → 0 < p₁ → p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ S θ : ℝ) (o : R2d) (W : Finset ℕ) (θW : ℕ → ℝ) (oW : ℕ → R2d), S₀ ≤ S → Sep (Y : Set R2d) →
      IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) → win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y →
      Fits (unitLattice θ o) Y (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2) →
      exIn 𝒯 (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S →
      (∀ k ∈ W, k < K ∧ Fits (unitLattice (θW k) (oW k)) Y (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2) ∧
        exIn 𝒯 (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S ∧ M ≤ S * tiltDist (θW k) θ) →
      (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S))
theorem stripAt_of {b : ℝ} (h : StripPrice b) : ∃ σ₀ > 0, StripAt b σ₀ := h
theorem card_shift (K : ℕ) (W : Finset ℕ) (hW : ∀ k ∈ W, k < K) : W.card ≤ ((Finset.range (K - 2)).filter fun k => k + 1 ∈ W).card + 2 := by
  have h1 : W ⊆ ((Finset.range (K - 2)).filter fun k => k + 1 ∈ W).image (fun k => k + 1) ∪ {0, K - 1} := by
    intro k hk
    have h2 := hW k hk
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    by_cases h3 : k = 0 ∨ k = K - 1
    · exact Or.inr h3
    · left
      push Not at h3
      have h4 : k - 1 + 1 = k := by omega
      exact ⟨k - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [h4]; exact hk⟩, h4⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_le_two))
set_option maxHeartbeats 1600000 in
theorem strip_use {b σ₀ ι σ ϑ ϑ₂ : ℝ} (hb : 0 < b) (hSt : StripAt b σ₀) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hϑ : ϑ ≤ ι * b / 8)
    (hϑ₂ : ϑ₂ ≤ ι * b / 40) (K : ℕ) (hK : 8 ≤ K) :
    ∃ M X : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N S : ℕ) (θ : ℝ) (p : R2d) (W : Finset ℕ) (Λ : ℕ → ℝ) (pΛ : ℕ → R2d), X ≤ S → 1 ≤ S → K * S ≤ N →
      (N : ℝ) ≤ 103 / 100 * (K * S) → Flat H (ι / (25 * K)) a N → H.FitsStrip ι σ a N θ p → H.Clean ι ϑ a N → (∀ k ∈ W, k < K ∧
        WideFit H ι σ (a + (k * S : ℕ)) S (Λ k) (pΛ k) ∧ exIn H.tri (H.band (a + (k * S : ℕ)) S (ι * S / 64) (6 * (ι * S))) ≤ ϑ₂ * S ∧ M ≤ S * tiltDist (Λ k) θ) →
      (b * (98 / 100) * ((W.card : ℝ) - 2) - b) * S ≤ exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) := by
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : ((K - 2 : ℕ) : ℝ) = K - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hιK : 0 < ι * K := by positivity
  have hιK8 : 8 * ι ≤ ι * K := by nlinarith
  obtain ⟨M, X, h⟩ := hSt (K - 2) (7 / 10 * ι) (9 / 10 * ι) (11 / 10 * (ι * K)) (19 / 10 * (ι * K)) (1 / 100) b (by norm_num) (by norm_num) (by positivity) (by linarith)
    (by linarith) (by linarith) hb
  refine ⟨M, X, fun A H a N S θ p W Λ pΛ hX hS hKS hNK hF hfit hcl hW => ?_⟩
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hKS' : (K : ℝ) * S ≤ N := by exact_mod_cast hKS
  have hιS : 0 < ι * S := by positivity
  set e := ι / (25 * K) * N with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 5 / 100 * (ι * S) := by
    have h1 : e ≤ ι / (25 * K) * (103 / 100 * (K * S)) := mul_le_mul_of_nonneg_left hNK (by positivity)
    have h2 : ι / (25 * K) * (103 / 100 * (K * S)) = 103 / 2500 * (ι * S) := by
      field_simp
      norm_num
    linarith
  have hιS1 : ι * S ≤ 1 / 200 * S := mul_le_mul_of_nonneg_right hι1 hS0.le
  have hKS8 : 8 * (S : ℝ) ≤ K * S := mul_le_mul_of_nonneg_right hK0 hS0.le
  have hιKS : ι * K * S = ι * (K * S) := by ring
  have hιKS1 : ι * (K * S) ≤ 1 / 200 * (K * S) := mul_le_mul_of_nonneg_right hι1 (by positivity)
  have hιKS8 : 8 * (ι * S) ≤ ι * (K * S) := by have := mul_le_mul_of_nonneg_left hKS8 hι.le; linarith
  have hιN1 : ι * (K * S) ≤ ι * N := mul_le_mul_of_nonneg_left hKS' hι.le
  have hιN2 : ι * N ≤ 103 / 100 * (ι * (K * S)) := by have := mul_le_mul_of_nonneg_left hNK hι.le; linarith
  set z₀ := pt (H.c a) (H.α a) S 0 with hz₀
  have hpos : ∀ z, pos z₀ (H.α a) z = pos (H.c a) (H.α a) z - S := by
    intro z
    have h1 := pos_pt (H.c a) (H.α a) S 0
    rw [← hz₀] at h1
    rw [pos_eq] at h1 ⊢
    rw [pos_eq]
    linarith
  have hlvl : ∀ z, lvl z₀ (H.α a) z = lvl (H.c a) (H.α a) z := by
    intro z
    have h1 := lvl_pt (H.c a) (H.α a) S 0
    rw [← hz₀] at h1
    rw [lvl_eq] at h1 ⊢
    rw [lvl_eq]
    linarith
  have hin : ∀ z, 0 ≤ pos z₀ (H.α a) z → pos z₀ (H.α a) z ≤ (K - 2) * S → 7 / 10 * (ι * S) ≤ lvl z₀ (H.α a) z → lvl z₀ (H.α a) z ≤ 19 / 10 * (ι * (K * S)) →
      z ∈ H.band a N (lvl z₀ (H.α a) z - e) (lvl z₀ (H.α a) z + e) ∧ z ∈ H.ends a N := by
    intro z h1 h2 h3 h4
    rw [hpos] at h1 h2
    rw [hlvl] at h3 h4 ⊢
    have h5 := hF.deep 0 N z (by omega) (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    simpa using h5
  have hsubAll : win z₀ (H.α a) 0 (((K - 2 : ℕ) : ℝ) * S) (7 / 10 * ι * S) (19 / 10 * (ι * K) * S) ⊆ H.band a N (6 / 10 * (ι * S)) (3 * ι * N) := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [hK2] at h2
    refine band_sub H le_rfl le_rfl ?_ ?_ (hin z h1 h2 (by linarith) (by linarith)).1
    · linarith
    · linarith
  have hsubDeep : win z₀ (H.α a) (1 / 100 * S) ((((K - 2 : ℕ) : ℝ) - 1 / 100) * S) (11 / 10 * (ι * K) * S) (19 / 10 * (ι * K) * S) ⊆
      H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    rw [hK2] at h2
    have h5 := hin z (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨band_sub H le_rfl le_rfl (by linarith) (by linarith) h5.1, h5.2⟩
  set W' := (Finset.range (K - 2)).filter fun k => k + 1 ∈ W with hW'
  have hcard := card_shift K W fun k hk => (hW k hk).1
  have hcard' : (W.card : ℝ) - 2 ≤ W'.card := by
    have : (W.card : ℝ) ≤ W'.card + 2 := by exact_mod_cast hcard
    linarith
  have hsubW : ∀ k ∈ W', win z₀ (H.α a) ((k + 1 / 100) * S) ((k + 1 - 1 / 100) * S) (7 / 10 * ι * S) (9 / 10 * ι * S) ⊆
      H.band (a + ((k + 1) * S : ℕ)) S (6 / 10 * (ι * S)) (ι * S) ∩ H.ends (a + ((k + 1) * S : ℕ)) S := by
    rintro k hk z ⟨⟨h1, h2⟩, h3, h4⟩
    have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have hk2 : (k + 1) * S + S ≤ N := by
      have h5 : k + 1 + 1 ≤ K := by omega
      have h6 := Nat.mul_le_mul_right S h5
      rw [add_mul _ 1, one_mul] at h6
      omega
    rw [hpos] at h1 h2
    rw [hlvl] at h3 h4
    have h5 := hF.deep ((k + 1) * S) S z hk2 (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    exact ⟨band_sub H le_rfl le_rfl (by linarith) (by linarith) h5.1, h5.2⟩
  have hfin := h A H.tri z₀ (H.α a) S θ p W' (fun k => Λ (k + 1)) (fun k => pΛ (k + 1)) hX H.hoop.sep H.del H.adm
    (fun z hz => (hsubAll hz).1)
    (by
      refine Fits.mono hfit hsubDeep hσ1 ?_
      rw [hK2]
      have h1 : (N : ℝ) ^ 2 ≤ (103 / 100 * (K * S)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNK 2
      have h2 : σ * ι ≤ 1 / 200 * (1 / 200) := mul_le_mul hσ2 hι1 hι.le (by norm_num)
      have h3 : σ * ι ^ 2 * (N : ℝ) ^ 2 ≤ σ * ι ^ 2 * (103 / 100 * (K * S)) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 0 ≤ ι * (K * S : ℝ) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_right h2 h4
      have h6 : σ * ι ^ 2 * (103 / 100 * (K * S : ℝ)) ^ 2 = 10609 / 10000 * (σ * ι * (ι * (K * S : ℝ) ^ 2)) := by ring
      have h7 : ((K : ℝ) - 2) * (19 / 10 * (ι * K) - 11 / 10 * (ι * K)) / 4000 * (S : ℝ) ^ 2 = 2 / 10000 * (ι * ((K - 2) * K) * (S : ℝ) ^ 2) := by ring
      have h8 : 3 / 4 * (ι * (K * S : ℝ) ^ 2) ≤ ι * ((K - 2) * K) * (S : ℝ) ^ 2 := by
        have h9 : 3 / 4 * (K : ℝ) ^ 2 ≤ (K - 2) * K := by nlinarith
        have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ ι * (S : ℝ) ^ 2 by positivity)
        nlinarith
      rw [h7]
      rw [h6] at h3
      linarith)
    (by
      refine (exIn_mono H (hsubDeep.trans (Set.inter_subset_left.trans (band_sub H le_rfl le_rfl (lo' := ι * N / 2) (hi' := 3 * ι * N) ?_ ?_)))).trans (le_trans hcl ?_)
      · linarith
      · linarith
      · have h1 : ϑ * N ≤ ι * b / 8 * N := mul_le_mul_of_nonneg_right hϑ (Nat.cast_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left hιN2 hb.le
        have h3 : 0 ≤ b * (ι * (K * S)) := by positivity
        linarith)
    (fun k hk => by
      have hk1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      obtain ⟨-, g1, g2, g3⟩ := hW (k + 1) (Finset.mem_filter.1 hk).2
      refine ⟨hk1, ?_, ?_, g3⟩
      · refine Fits.mono g1 ((hsubW k hk).trans (Set.inter_subset_inter_left _ (band_sub H le_rfl le_rfl (by linarith) (by linarith)))) hσ1 ?_
        have h2 : σ * ι ≤ 1 / 200 * (1 / 200) := mul_le_mul hσ2 hι1 hι.le (by norm_num)
        have h4 : 0 ≤ ι * (S : ℝ) ^ 2 := by positivity
        have h5 := mul_le_mul_of_nonneg_right h2 h4
        linarith
      · refine (exIn_mono H ((hsubW k hk).trans (Set.inter_subset_left.trans (band_sub H le_rfl le_rfl (lo' := ι * S / 64) (hi' := 6 * (ι * S)) ?_ ?_)))).trans (g2.trans ?_)
        · linarith
        · linarith
        · have h1 := mul_le_mul_of_nonneg_right hϑ₂ hS0.le
          have h2 : 0 ≤ b * (ι * S) := by positivity
          linarith)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS0.le) (hfin.trans (exIn_mono H hsubAll))
  have := mul_le_mul_of_nonneg_left hcard' (show 0 ≤ b * (98 / 100) by positivity)
  linarith
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.Block.GeoFlat
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ge
theorem under_chord {K : Set R2d} (hK : Convex ℝ K) {z₀ p q y z : R2d} {φ X Y : ℝ} (hp : p ∈ K) (hq : q ∈ K) (hy : y ∈ K) (p1 : pos z₀ φ p ≤ -X) (q1 : X ≤ pos z₀ φ q)
    (p2 : -Y ≤ lvl z₀ φ p) (q2 : -Y ≤ lvl z₀ φ q) (y1 : pos z₀ φ y = pos z₀ φ z) (y2 : lvl z₀ φ y ≤ lvl z₀ φ z) (z1 : |pos z₀ φ z| ≤ X) (z2 : lvl z₀ φ z ≤ -Y) : z ∈ K := by
  have z3 := abs_le.1 z1
  obtain ⟨s, s0, s1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ) (x := pos z₀ φ z) hK hp hq (p1.trans z3.1) (z3.2.trans q1)
  refine Rim.mem_of_between hK hy hs y1 hsx y2 (z2.trans ?_)
  rw [Rim.lvl_comb]
  have k1 := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ 1 - s)
  have k2 := mul_le_mul_of_nonneg_left q2 s0
  linarith
theorem deep_lvl {o z₀ : R2d} {φ φ' κ P Q : ℝ} (h : ‖e φ' - e φ‖ ≤ κ) (hQ : 0 ≤ Q) :
    lvl o φ (Price.pt z₀ φ' P (-Q)) ≤ lvl o φ z₀ + κ * |P| - Q * (1 - κ) := by
  have h1 := lvl_sub o φ (Price.pt z₀ φ' P (-Q)) z₀
  rw [Price.pt, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e (φ' + π / 2), add_sub_add_right_eq_sub, ← inner_e_e,
    real_inner_comm (e (φ + π / 2)), real_inner_comm (e φ)] at h1
  have h2 := inner_near h (φ + π / 2)
  have h3 := (abs_le.1 (inner_near h φ)).1
  rw [add_sub_cancel_left, Real.cos_pi_div_two, sub_zero] at h2
  rw [sub_self, Real.cos_zero] at h3
  have h4 : P * inner ℝ (e (φ + π / 2)) (e φ') ≤ κ * |P| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left (by linarith : 1 - κ ≤ (inner ℝ (e φ) (e φ') : ℝ)) hQ
  rw [Price.pt]
  linarith
theorem dist_pt_le (z₀ : R2d) (φ P Q : ℝ) : dist (Price.pt z₀ φ P Q) z₀ ≤ |P| + |Q| := by
  rw [dist_eq_norm, Price.pt, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
variable (S : Runs)
theorem corner_line {n : ℕ} (ht : ∀ j l : ℤ, S.a n ≤ j → j < S.a n + S.N n → S.a n ≤ l → l < S.a n + S.N n → |(S.H n).α j - (S.H n).α l| ≤ K₁ S / S.R n)
    {l j : ℤ} (l1 : S.a n ≤ l) (l2 : l < S.a n + S.N n) (j1 : S.a n ≤ j) (j2 : j ≤ S.a n + S.N n) :
    ‖(S.H n).c j - (S.H n).c l - ((l : ℝ) - j) • e ((S.H n).α l + π)‖ ≤ K₁ S / S.R n * |(j : ℝ) - l| := by
  have h1 := chain_abs (f := (S.H n).c) (u := e ((S.H n).α l)) (κ := K₁ S / S.R n) (p := l) (q := j) fun i hi => by
    rw [(S.H n).c_step]
    exact (dist_e_le _ _).trans (ht i l (by omega) (by omega) l1 l2)
  have h2 : ((l : ℝ) - j) • e ((S.H n).α l + π) = ((j : ℝ) - l) • e ((S.H n).α l) := by
    rw [e_add_pi]
    module
  rwa [h2]
theorem corner_dist {A : Finset R2d} (H : Rim.RimData A) (l j : ℤ) : dist (H.c j) (H.c l) ≤ |(j : ℝ) - l| := by
  have h1 := chain_abs (f := H.c) (u := 0) (κ := 1) (p := l) (q := j) fun i _ => by rw [H.c_step, sub_zero, norm_e]
  rwa [smul_zero, sub_zero, one_mul, ← dist_eq_norm] at h1
theorem c_injOn {n : ℕ} (h : (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π) : Set.InjOn (S.H n).c (Set.Icc (S.a n) (S.a n + S.N n)) := by
  intro i hi j hj hij
  have h1 := (S.H n).c_polar i
  have h2 := (S.H n).c_polar j
  rw [← hij] at h2
  replace h2 := h1.symm.trans h2
  have h3 : 0 < ‖(S.H n).c i - (S.H n).o‖ := by
    have h4 := ((S.H n).radius_bounds i).1
    change (S.H n).D / 2 - 11 / 10 * S.R n ≤ _ at h4
    rw [← R_sq S n] at h4
    have := R_ge S n
    nlinarith
  have hm := (S.H n).φ_mono.monotone
  have m1 := hm hi.1
  have m2 := hm hi.2
  have m3 := hm hj.1
  have m4 := hm hj.2
  refine (S.H n).φ_mono.injective (eq_of_e_eq (smul_right_injective _ h3.ne' h2) ?_)
  rw [abs_lt]
  constructor <;> linarith [Real.pi_pos]
theorem count_corners {n : ℕ} (h : (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π) {l : ℤ} {s : ℕ} (l1 : S.a n ≤ l - s) (l2 : l + s ≤ S.a n + S.N n) {φ' X Y : ℝ}
    (hs : (s : ℝ) ≤ X) (hY : ∀ j : ℤ, l - s ≤ j → j ≤ l + s → -Y ≤ lvl ((S.H n).c l) φ' ((S.H n).c j)) :
    2 * s + 1 ≤ {q ∈ (S.A n : Set R2d) | |pos ((S.H n).c l) φ' q| ≤ X ∧ q ∈ frontier (hull (S.A n)) ∧ -Y ≤ lvl ((S.H n).c l) φ' q}.ncard := by
  classical
  have h1 : (((Finset.Icc (l - s) (l + s)).image (S.H n).c : Finset R2d) : Set R2d) ⊆
      {q ∈ (S.A n : Set R2d) | |pos ((S.H n).c l) φ' q| ≤ X ∧ q ∈ frontier (hull (S.A n)) ∧ -Y ≤ lvl ((S.H n).c l) φ' q} := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    rw [Finset.mem_Icc] at hj
    refine ⟨Finset.mem_coe.2 ((S.H n).c_mem j), ?_, (S.H n).c_frontier j, hY j hj.1 hj.2⟩
    have k1 := Price.abs_pos_sub_le ((S.H n).c l) φ' ((S.H n).c j) ((S.H n).c l)
    have k2 : pos ((S.H n).c l) φ' ((S.H n).c l) = 0 := by simp [pos]
    rw [k2, sub_zero] at k1
    refine (k1.trans (corner_dist (S.H n) l j)).trans (le_trans ?_ hs)
    have v1 : ((l - s : ℤ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have v2 : (j : ℝ) ≤ ((l + s : ℤ) : ℝ) := by exact_mod_cast hj.2
    push_cast at v1 v2
    rw [abs_le]
    constructor <;> linarith
  have h2 := Set.ncard_le_ncard h1 ((S.A n).finite_toSet.subset fun q hq => hq.1)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, Int.card_Icc] at h2
  · omega
  · refine (c_injOn S h).mono fun j hj => ?_
    rw [Finset.coe_Icc] at hj
    exact ⟨l1.trans hj.1, hj.2.trans l2⟩
end Ge
theorem flatRim : FlatRim := by
  intro S
  have hK := Ge.K₁_nonneg S
  have hlam := S.lam_pos
  obtain ⟨K, hKdef⟩ : ∃ K, K = Ge.K₁ S := ⟨_, rfl⟩
  rw [← hKdef] at hK
  refine ⟨K + 1, by linarith, fun x ρ ε hx hxl hρ h1 h2 hε => ?_⟩
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ε / 2 ∧ κ * (1 + 2 * ρ) ≤ ρ / 2 :=
    ⟨min 1 (min (ε / 2) (ρ / 2 / (1 + 2 * ρ))), lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  filter_upwards [Ge.near S (M := S.lam) hlam hκ0, Ge.ev_N S hρ, Ge.turn_in S, Ge.phi_lt S, Ge.under_hull S (M := S.lam + 2 * ρ + 1) (by positivity) (half_pos hρ),
    Ge.ev_R S ((22 + 2 * K * ρ) / ρ), Ge.ev_R S (1 / (ε * ρ)), Ge.ev_R S (2 / ε)] with n e1 e2 e3 e4 e5 e6 e7 e8
  have hR := Ge.R_pos S n
  rw [div_le_iff₀ hρ] at e6
  rw [div_le_iff₀ (by positivity)] at e7
  rw [div_le_iff₀ hε] at e8
  have hKρ : 0 ≤ K * ρ := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S.R n * ρ := ⟨_, rfl⟩
  have hY1 : 22 + 2 * (K * ρ) ≤ Y := by rw [hY]; linarith
  have x1 : 2 * Y ≤ S.R n * x := by
    have := mul_le_mul_of_nonneg_left h1 hR.le
    rw [hY]
    linarith
  have x2 : S.R n * x + 2 * Y ≤ S.lam * S.R n := by
    have := mul_le_mul_of_nonneg_left h2 hR.le
    rw [hY]
    linarith
  have hN : S.lam * S.R n - Y ≤ S.N n := by
    have := (abs_le.1 e2).1
    rw [hY]
    linarith
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ S.R n * x ∧ S.R n * x < m + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, Y / 2 + 10 + K * ρ ≤ s ∧ (s : ℝ) < Y / 2 + 10 + K * ρ + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have s3 : (s : ℝ) ≤ Y := by linarith
  have ms : s < m := by
    have : (s : ℝ) < m := by linarith
    exact_mod_cast this
  have msN : m + s ≤ S.N n := by
    have : (m : ℝ) + s ≤ S.N n := by linarith
    exact_mod_cast this
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = S.a n + S.N n - m := ⟨_, rfl⟩
  have hl' : (l : ℝ) = S.a n + S.N n - m := by rw [hl]; push_cast; ring
  obtain ⟨d1, -, d3⟩ := e1 l (by rw [hl', sub_sub_cancel_left, abs_neg, Nat.abs_cast]; linarith)
  rw [hl', sub_sub_cancel] at d3
  have d2 : ‖e ((S.H n).α l + π) - e S.φ‖ ≤ κ := by
    rw [e_add_pi, ← neg_add', norm_neg]
    exact d1
  have line := fun j => Ge.corner_line S e3 (l := l) (j := j) (by omega) (by omega)
  rw [← hKdef] at line e3
  have near : ∀ j : ℤ, l - s ≤ j → j ≤ l + s →
      |pos ((S.H n).c l) ((S.H n).α l + π) ((S.H n).c j) - ((l : ℝ) - j)| ≤ K * ρ ∧ |lvl ((S.H n).c l) ((S.H n).α l + π) ((S.H n).c j)| ≤ K * ρ := by
    intro j j1 j2
    refine Ge.coords ((line j (by omega) (by omega)).trans ?_)
    have v1 : ((l - s : ℤ) : ℝ) ≤ j := by exact_mod_cast j1
    have v2 : (j : ℝ) ≤ ((l + s : ℤ) : ℝ) := by exact_mod_cast j2
    push_cast at v1 v2
    have v3 : |(j : ℝ) - l| ≤ S.R n * ρ := by
      rw [← hY, abs_le]
      constructor <;> linarith
    calc K / S.R n * |(j : ℝ) - l| ≤ K / S.R n * (S.R n * ρ) := mul_le_mul_of_nonneg_left v3 (by positivity)
      _ = K * ρ := by field_simp
  obtain ⟨s₀, s4, s5⟩ : ∃ s₀ : ℕ, (s₀ : ℝ) ≤ Y / 2 ∧ Y / 2 < s₀ + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have s6 : s₀ ≤ s := by
    have : (s₀ : ℝ) ≤ s := by linarith
    exact_mod_cast this
  refine ⟨(S.H n).c l, (S.H n).α l + π, 2 * s₀ + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have k1 : (S.H n).c l - (S.o n + (S.R n * x) • e S.φ) = ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) + ((m : ℝ) - S.R n * x) • e S.φ := by module
    have k2 : ‖((m : ℝ) - S.R n * x) • e S.φ‖ ≤ 1 := by
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [k1]
    have k3 := mul_le_mul_of_nonneg_right hκ2 hR.le
    linarith [norm_add_le ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) (((m : ℝ) - S.R n * x) • e S.φ)]
  · rw [dist_eq_norm]
    linarith
  · have k1 := tiltDist_triangle ((S.H n).α l + π) ((S.H n).α l) (S.β n)
    have k0 : tiltDist ((S.H n).α l + π) ((S.H n).α l) = 0 := Ge.tilt_zero (m := 1) (by push_cast; ring)
    have k2 := (tiltDist_le_abs ((S.H n).α l) (S.β n)).trans (e3 l (S.i n) (by omega) (by omega) (S.lo n) (S.hi n))
    rw [k0, zero_add] at k1
    have k3 := (le_div_iff₀ hR).1 (k1.trans k2)
    linarith
  · intro z hz _
    have k1 := (S.H n).side_normal l (left_mem_segment ℝ _ _) hz
    have k2 : e ((S.H n).α l + π + π / 2) = e ((S.H n).α l - π / 2) := by
      rw [← e_add_two_pi ((S.H n).α l - π / 2)]
      congr 1
      ring
    rw [lvl, k2]
    linarith
  · intro z hz
    rw [mem_slab, ← hY] at hz
    obtain ⟨z1, z2, z3⟩ := hz
    obtain ⟨u1, u2⟩ := near (l + s) (by omega) le_rfl
    obtain ⟨w1, w2⟩ := near (l - s) le_rfl (by omega)
    push_cast at u1 w1
    rw [show (l : ℝ) - (l + s) = -s by ring] at u1
    rw [show (l : ℝ) - (l - s) = s by ring] at w1
    have u3 := abs_le.1 u1
    have u4 := abs_le.1 u2
    have w3 := abs_le.1 w1
    have w4 := abs_le.1 w2
    refine Ge.under_chord (convex_convexHull ℝ _) (y := Price.pt ((S.H n).c l) ((S.H n).α l + π) (pos ((S.H n).c l) ((S.H n).α l + π) z) (-Y)) (X := Y / 2 + 10)
      (Y := K * ρ) ((S.H n).c_mem_hull (l + s)) ((S.H n).c_mem_hull (l - s)) ?_ (by linarith) (by linarith) u4.1 w4.1 (Price.pos_pt _ _ _ _)
      (by rw [Price.lvl_pt]; exact z2) z1 (by linarith)
    set P := pos ((S.H n).c l) ((S.H n).α l + π) z
    set y := Price.pt ((S.H n).c l) ((S.H n).α l + π) P (-Y)
    have hP : |P| ≤ Y := by linarith
    have hY0 : 0 ≤ Y := by linarith
    have r1 : dist y (S.o n) ≤ (S.lam + 2 * ρ + 1) * S.R n := by
      have k1 := Ge.dist_pt_le ((S.H n).c l) ((S.H n).α l + π) P (-Y)
      rw [abs_neg, abs_of_nonneg hY0] at k1
      have k2 : dist ((S.H n).c l) (S.o n) ≤ κ * S.R n + m := by
        rw [dist_eq_norm]
        have k3 := norm_add_le ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) ((m : ℝ) • e S.φ)
        rw [sub_add_cancel, norm_smul, norm_e, mul_one, Real.norm_eq_abs, Nat.abs_cast] at k3
        linarith
      have k4 := mul_le_mul_of_nonneg_right hκ1 hR.le
      have k5 := dist_triangle y ((S.H n).c l) (S.o n)
      change dist y _ ≤ _ at k1
      have k6 : (S.lam + 2 * ρ + 1) * S.R n = S.lam * S.R n + 2 * Y + S.R n := by rw [hY]; ring
      linarith
    have o1 : pos (S.o n) S.φ (S.o n) = 0 := by simp [pos]
    have o2 : lvl (S.o n) S.φ (S.o n) = 0 := by simp [lvl]
    have r2 := (Price.abs_pos_sub_le (S.o n) S.φ y (S.o n)).trans r1
    have r3 := (Price.abs_lvl_sub_le (S.o n) S.φ y (S.o n)).trans r1
    rw [o1, sub_zero] at r2
    rw [o2, sub_zero] at r3
    refine e5 y r2 (abs_le.1 r3).1 ?_
    have r4 := Ge.deep_lvl (o := S.o n) (z₀ := (S.H n).c l) (P := P) d2 hY0
    change lvl (S.o n) S.φ y ≤ _ at r4
    have r5 := (abs_le.1 (Ge.coords d3).2).2
    have r6 := mul_le_mul_of_nonneg_left hP hκ0.le
    have r7 : κ * S.R n + κ * Y + κ * Y ≤ Y / 2 := by
      have := mul_le_mul_of_nonneg_right hκ3 hR.le
      rw [hY]
      linarith
    have r8 : ρ / 2 * S.R n = Y / 2 := by rw [hY]; ring
    rw [r8]
    linarith
  · push_cast
    have k1 : ε * S.R n * ρ = S.R n * (ε * ρ) := by ring
    rw [k1, ← hY, abs_le]
    constructor <;> linarith
  · refine Nat.cast_le.2 (Ge.count_corners S e4 (s := s₀) (by omega) (by omega) (by rw [← hY]; exact s4) fun j j1 j2 => ?_)
    have := (abs_le.1 (near j (by omega) (by omega)).2).1
    linarith
end
end E99Hoop.Block
end

section -- E99Hoop.Box.Classes
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Cl
variable {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d}
theorem exists_fitsAt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ (y : R2d) (s : ℝ), 0 < s → Metric.closedBall y s ⊆ G → μ.real (Metric.closedBall y s) < ϑ * s → ∃ d : ℕ → ℝ, FitsAt R Y o σ ε d y s := by
  obtain ⟨ϑ, hϑ, H₀, hD⟩ := oneLatticeDisk_large σ hσ ε hε
  refine ⟨ϑ, hϑ, fun y s hs hG hm => ?_⟩
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : R2d), Fits (unitLattice θ oL) (Y n : Set R2d) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2) := by
    filter_upwards [h.clean y s hs.le hG, h.exMeet_lt hs.le (sub_pos.2 hm) hG, h.top.eventually_ge_atTop (H₀ / s)] with n h1 h2 h3
    refine hD (Y n) (tri n) _ _ ((div_le_iff₀ hs).1 h3) (h.sep n) (h.del n) h1 (h2.le.trans (le_of_eq ?_))
    ring
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : R2d), Fits (unitLattice θ oL) (Y n : Set R2d) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec
theorem near_comp {R d d' : ℕ → ℝ} (h : Limit.Near R d d') {φ : ℕ → ℕ} (hφ : StrictMono φ) : Limit.Near (R ∘ φ) (d ∘ φ) (d' ∘ φ) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hφ.tendsto_atTop.eventually hC⟩
def classesComp (K : Classes G R Y o μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Classes G (R ∘ φ) (Y ∘ φ) (o ∘ φ) μ where
  ι := K.ι
  countable := K.countable
  E := K.E
  part := K.part
  dir := fun i => K.dir i ∘ φ
  far := fun i j hij => (K.far i j hij).comp hφ.tendsto_atTop
  fits := K.fits.mono fun x hx i hi σ hσ ε hε => by
    obtain ⟨s₀, hs₀, h⟩ := hx i hi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨d, h1, h2⟩ := h s hs hss
    exact ⟨d ∘ φ, h1.comp hφ, near_comp h2 hφ⟩
  iso := K.iso
end Cl
theorem classesExist : ClassesExist := by
  intro G R Y o tri μ _ _ h
  classical
  obtain ⟨σa, hσa, hnear⟩ := exists_near latticeUnique
  obtain ⟨ϑ₀, hϑ₀, hfit⟩ := Cl.exists_fitsAt h hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense (R2d × ℝ)
  have : Countable Q := hQc.to_subtype
  let d : Q → ℕ → ℝ := fun q => if hq : ∃ d, FitsAt R Y o σa (1 / 1000) d q.1.1 q.1.2 then hq.choose else 0
  have hd : ∀ q : Q, Dens.Clean G μ (ϑ₀ / 2) q.1.1 q.1.2 → FitsAt R Y o σa (1 / 1000) (d q) q.1.1 q.1.2 := by
    intro q hq
    have h1 : ∃ d, FitsAt R Y o σa (1 / 1000) d q.1.1 q.1.2 :=
      hfit _ _ hq.1 hq.2.1 (hq.2.2.trans_lt (by have := mul_pos hϑ₀ hq.1; linarith))
    simp only [d, dif_pos h1]
    exact h1.choose_spec
  obtain ⟨φ, hφ, -, hdich⟩ := Limit.exists_extraction R d
  have h' := h.comp hφ
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (R ∘ φ) n := h'.top.eventually_ge_atTop 0
  let S : Setoid Q := {
    r := fun q q' => Limit.Near (R ∘ φ) (d q ∘ φ) (d q' ∘ φ)
    iseqv := ⟨fun q => Limit.Near.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans hR0 h2⟩ }
  obtain ⟨q₀, hq₀⟩ := hQ.nonempty
  let labQ : R2d → ℝ → Quotient S := fun y s => if hq : (y, s) ∈ Q then Quotient.mk S ⟨(y, s), hq⟩ else Quotient.mk S ⟨q₀, hq₀⟩
  have hlabQ : ∀ q : Q, labQ q.1.1 q.1.2 = Quotient.mk S q := fun q => by
    have h1 : (q.1.1, q.1.2) ∈ Q := q.2
    simp only [labQ, dif_pos h1]
  obtain ⟨lab, hcomp, hlab⟩ := Dens.exists_real_labels (G := G) (m := μ) hϑ₀ Q hQ labQ (by
    rintro p hp p' hp' hc hc' h1 h2 ⟨w, hw⟩
    rw [hlabQ ⟨p, hp⟩, hlabQ ⟨p', hp'⟩]
    refine Quotient.sound (s := S) ?_
    have h0 := hc.1
    have h0' := hc'.1
    have h3 : p.2 ^ 2 ≤ (201 / 100 * p'.2) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    exact hnear h'.top h'.sep ((hd ⟨p, hp⟩ hc).comp hφ) ((hd ⟨p', hp'⟩ hc').comp hφ) (by positivity)
      (hw.trans Set.inter_subset_left) (hw.trans Set.inter_subset_right) (by nlinarith) (by nlinarith))
  have hϑ : 0 < 49 / 100 * ϑ₀ := by positivity
  refine ⟨φ, hφ, ⟨{
    ι := Quotient S
    countable := inferInstance
    E := Dens.classOf G μ (49 / 100 * ϑ₀) lab
    part := Dens.classOf_isPartition h.isOpen hϑ hcomp
    dir := fun i => d i.out ∘ φ
    far := fun i j hij => (hdich i.out j.out).resolve_left fun hn => hij ?_
    fits := ?_
    iso := ⟨_, by positivity, Dens.iso_of_labels hϑ hcomp⟩ }⟩⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := S) hn
  · filter_upwards [Dens.ae_mass_div_tendsto_zero μ] with x hx i hxi σ hσ ε hε
    obtain ⟨δ, hδ, hxi⟩ := hxi
    obtain ⟨ϑ', hϑ', hfit'⟩ := Cl.exists_fitsAt h' (lt_min hσ hσa) (lt_min hε (show (0 : ℝ) < 1 / 1000 by norm_num))
    obtain ⟨ρ, hρ, hsmall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hx.eventually_lt_const hϑ')
    have hρ : 0 < ρ := hρ
    have hm := lt_min hδ hρ
    refine ⟨min δ ρ / 2, by linarith, fun s hs hs0 => ?_⟩
    have hsδ : s < δ := by linarith [min_le_left δ ρ]
    have hsρ : s < ρ := by linarith [min_le_right δ ρ]
    have hmass : μ.real (Metric.closedBall x s) < ϑ' * s := by
      have h1 : μ.real (Metric.closedBall x s) / s < ϑ' := hsmall ⟨hs, hsρ⟩
      rwa [div_lt_iff₀ hs] at h1
    obtain ⟨hcl, hli⟩ := hxi s hs hsδ
    obtain ⟨d', hd'⟩ := hfit' x s hs hcl.2.1 hmass
    obtain ⟨p, hpQ, hp1, hp2, hp3, hp4, hp5⟩ := hlab x s (hcl.weaken hϑ)
    have hp0 := hp4.1
    refine ⟨d', hd'.weaken (min_le_left _ _) (min_le_left _ _), ?_⟩
    have hn1 : Limit.Near (R ∘ φ) d' (d ⟨p, hpQ⟩ ∘ φ) :=
      hnear h'.top h'.sep (w := p.1) (t := p.2) (hd'.weaken (min_le_right _ _) (min_le_right _ _)) ((hd ⟨p, hpQ⟩ hp4).comp hφ) hp0 hp1 subset_rfl
        (by
          have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 999 / 1000 * s by positivity) hp2 2
          nlinarith) (by
          change 1 / 1000 * p.2 ^ 2 ≤ _
          nlinarith)
    refine hn1.trans hR0 (Quotient.exact (s := S) ?_)
    rw [Quotient.out_eq, ← hlabQ ⟨p, hpQ⟩, ← hp5, hli]
end
end E99Hoop.Box
end

section -- E99Hoop.Box.Collar
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Co
open Price Price.Col
theorem chain_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (N : ℕ) :
    ∃ ϑ > 0, ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ],
      Lim G R Y o tri μ → ∀ (y : ℕ → R2d) (r : ℝ), 0 < r → (∀ j < N, Metric.closedBall (y j) r ⊆ G) →
      (∀ j < N, 0 < j → ∃ i < j, dist (y i) (y j) ≤ r / 2) → (∀ j < N, μ.real (Metric.closedBall (y j) r) < ϑ * r) →
      ∃ d : ℕ → ℝ, ∀ᶠ n in atTop, ∃ oL : R2d,
        Fits (unitLattice (d n) oL) (Y n : Set R2d) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2) := by
  obtain ⟨ϑ, hϑ, hD⟩ := D3 σ hσ ε hε (1 / 2) (by norm_num) N
  refine ⟨ϑ, hϑ, fun {G R Y o tri μ} _ h y r hr hG hch hm => ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ Set.Iio N, CleanOn (tri n) (disk (R n) (o n) (y j) r) ∧
      exMeet (tri n) (disk (R n) (o n) (y j) r) ≤ ϑ * (R n * r) := by
    refine (eventually_all_finite (Set.finite_Iio N)).2 fun j hj => ?_
    filter_upwards [h.clean (y j) r hr.le (hG j hj), h.exMeet_lt (y := y j) hr.le (sub_pos.2 (hm j hj)) (hG j hj)] with n h2 h3
    refine ⟨h2, h3.le.trans (le_of_eq ?_)⟩
    ring
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : R2d),
      Fits (unitLattice θ oL) (Y n : Set R2d) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2) := by
    filter_upwards [h1, h.top.eventually_ge_atTop (1 / ϑ / r), h.top.eventually_gt_atTop 0] with n h2 h3 hR
    have hH : 0 < R n * r := mul_pos hR hr
    refine hD (Y n) (tri n) (fun j => o n + R n • y j) (fun _ => R n * r) (R n * r) ((div_le_iff₀ hr).1 h3)
      (h.sep n) (h.del n) (fun j _ => ⟨by linarith, le_rfl⟩) (fun j hj hj0 => ?_) fun j hj => h2 j hj
    obtain ⟨i, hi, hd⟩ := hch j hj hj0
    refine ⟨i, hi, o n + R n • y j, Set.subset_inter (Metric.closedBall_subset_closedBall' ?_)
      (Metric.closedBall_subset_closedBall (by linarith))⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le, dist_comm]
    have := mul_le_mul_of_nonneg_left hd hR.le
    linarith
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : R2d),
      Fits (unitLattice θ oL) (Y n : Set R2d) (⋃ j < N, disk (R n) (o n) (y j) r) σ (ε * (R n * r) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec
theorem disk_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ],
      Lim G R Y o tri μ → ∀ (y : R2d) (r : ℝ), 0 < r → Metric.closedBall y r ⊆ G → μ.real (Metric.closedBall y r) < ϑ * r →
      ∃ d : ℕ → ℝ, FitsAt R Y o σ ε d y r := by
  obtain ⟨ϑ, hϑ, hc⟩ := chain_fits D3 hσ hε 1
  refine ⟨ϑ, hϑ, fun {G R Y o tri μ} _ h y r hr hG hm => ?_⟩
  obtain ⟨d, hd⟩ := hc h (fun _ => y) r hr (fun _ _ => hG) (fun j hj hj0 => absurd hj (by omega)) fun _ _ => hm
  exact ⟨d, hd.mono fun n ⟨oL, hn⟩ =>
    ⟨oL, hn.mono (fun w hw => Set.mem_iUnion₂.2 ⟨0, one_pos, hw⟩) le_rfl le_rfl⟩⟩
theorem near_class (D3 : OneLatticeChain) (D5 : LatticeUnique) : ∃ σa > 0, ∃ k > 0, ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d}
    {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], Lim G R Y o tri μ → ∀ (K : Classes G R Y o μ)
    (i : K.ι) {z y : R2d} {r s ε : ℝ} {d : ℕ → ℝ}, 0 < r → Metric.closedBall z r ⊆ G →
    (∀ t, 0 < t → t ≤ r → μ.real (Metric.closedBall z t) < k * t) →
    (∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ d', FitsAt R Y o σa (1 / 1000) d' z s ∧ Limit.Near R d' (K.dir i)) →
    FitsAt R Y o σa ε d y s → Metric.closedBall z r ⊆ Metric.closedBall y s → ε * s ^ 2 ≤ r ^ 2 / 100 →
    Limit.Near R d (K.dir i) := by
  obtain ⟨σa, hσa, hnear⟩ := exists_near D5
  obtain ⟨k, hk, hfit⟩ := disk_fits D3 hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨σa, hσa, k, hk, fun {G R Y o tri μ} _ h K i {z y r s ε d} hr hG hlight hcl hd hsub hε => ?_⟩
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := h.top.eventually_ge_atTop 0
  have hzG : ∀ t ≤ r, Metric.closedBall z t ⊆ G := fun t ht => (Metric.closedBall_subset_closedBall ht).trans hG
  have hhalf : ∀ m : ℕ, ∃ d', FitsAt R Y o σa (1 / 1000) d' z (r / 2 ^ m) ∧ Limit.Near R d d' := by
    intro m
    induction m with
    | zero =>
      obtain ⟨d', hd'⟩ := hfit h z r hr hG (hlight r hr le_rfl)
      refine ⟨d', by simpa using hd', ?_⟩
      exact hnear h.top h.sep hd hd' hr hsub subset_rfl hε (by nlinarith)
    | succ m ih =>
      obtain ⟨d₁, hd₁, hDd⟩ := ih
      have h3 : 0 < r / 2 ^ (m + 1) := by positivity
      have h4 : r / 2 ^ (m + 1) ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
      have h5 : r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
      obtain ⟨d', hd'⟩ := hfit h z _ h3 (hzG _ h4) (hlight _ h3 h4)
      refine ⟨d', hd', hDd.trans hR0 ?_⟩
      refine hnear h.top h.sep hd₁ hd' h3 (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl ?_ (by nlinarith)
      rw [h5]
      nlinarith
  obtain ⟨s₀, hs₀, h6⟩ := hcl
  obtain ⟨m, hm⟩ := exists_nat_gt (r / s₀)
  have h7 : 0 < r / 2 ^ m := by positivity
  have h8 : r / 2 ^ m ≤ s₀ := by
    have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hs₀).1 (hm.trans h9)
    linarith
  obtain ⟨d₁, hd₁, hDd⟩ := hhalf m
  obtain ⟨d₂, hd₂, hdi⟩ := h6 _ h7 h8
  exact (hDd.trans hR0 (hnear h.top h.sep hd₁ hd₂ h7 subset_rfl subset_rfl (by nlinarith) (by nlinarith))).trans hR0 hdi
theorem volume_slab_ne_top (x : R2d) (φ l a c : ℝ) : volume (slab x φ l a c) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := x) (r := l + (|a| + |c|))).ne (measure_mono fun z hz => ?_)
  exact mem_ball_of_slab hz (k := |a| + |c|) (by linarith [neg_abs_le a, abs_nonneg c]) (by linarith [le_abs_self c, abs_nonneg a]) le_rfl
end Co
open Co Price Price.Col
theorem collarFits_of (D3 : OneLatticeChain) (D5 : LatticeUnique) : CollarFits := by
  intro l a c κ hl hac hκ σ hσ ε hε
  obtain ⟨σa, hσa, k, hk, hnear⟩ := Co.near_class D3 D5
  obtain ⟨N, hgrid⟩ := exists_grid hl hac hκ
  have hσ₁ : 0 < min σ σa := lt_min hσ hσa
  have hε₁ : 0 < min (ε / κ ^ 2) (1 / 1000) := lt_min (by positivity) (by norm_num)
  obtain ⟨ϑ₃, hϑ₃, hchain⟩ := Co.chain_fits D3 hσ₁ hε₁ N
  have hpi := Real.pi_pos
  have hV : 0 < l * (c - a) := mul_pos hl (by linarith)
  refine ⟨min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))), lt_min (by positivity) (lt_min one_pos (by positivity)), ?_⟩
  set ϑ := min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))) with hϑdef
  have hϑ0 : 0 < ϑ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hϑ1 : ϑ ≤ ϑ₃ * κ := min_le_left _ _
  have hϑ2 : ϑ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ3 : 25 * π / k ^ 2 * ϑ ≤ l * (c - a) := by
    have h1 : ϑ ≤ k ^ 2 * (l * (c - a)) / (25 * π) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  clear_value ϑ
  intro G R Y o tri μ _ h K x φ ρ hρ hB hM
  set S := slab x φ (l * ρ) (a * ρ) (c * ρ) with hS
  set W := slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) with hW
  obtain ⟨y, hy1, hy2, hy3⟩ := hgrid x φ ρ hρ
  have hr : 0 < κ * ρ := mul_pos hκ hρ
  have hdisk : ∀ z ∈ S, ∃ j < N, Metric.closedBall z (κ * ρ / 2) ⊆ Metric.closedBall (y j) (κ * ρ) := by
    intro z hz
    obtain ⟨j, hj, hd⟩ := hy3 z hz
    exact ⟨j, hj, Metric.closedBall_subset_closedBall' (by linarith)⟩
  obtain ⟨d, hd⟩ := hchain h y (κ * ρ) hr (fun j hj => (hy1 j hj).trans hB) hy2 fun j hj => by
    refine lt_of_le_of_lt (measureReal_mono (hy1 j hj) (measure_ne_top _ _)) (hM.trans_le ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hϑ1 hρ.le
  refine ⟨d, ?_, fun i hE => ?_⟩
  · filter_upwards [hd, h.top.eventually_gt_atTop 0] with n ⟨oL, hn⟩ hR
    refine ⟨oL, hn.mono (fun w hw => ?_) (min_le_left _ _) ?_⟩
    · obtain ⟨j, hj, hj'⟩ := hdisk _ (inv_smul_mem_slab hR hw)
      exact Set.mem_iUnion₂.2 ⟨j, hj, (mem_disk hR).2 (hj' (Metric.mem_closedBall_self (by positivity)))⟩
    · have h1 : min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      calc min (ε / κ ^ 2) (1 / 1000) * (R n * (κ * ρ)) ^ 2 = min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 * (R n * ρ) ^ 2 := by ring
        _ ≤ ε * (R n * ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  let T : Set R2d := {z | ∃ t, 0 < t ∧ t ≤ κ * ρ / 2 ∧ Metric.closedBall z t ⊆ W ∧ k * t ≤ μ.real (Metric.closedBall z t)}
  have hT : volume T ≤ ENNReal.ofReal (25 * π / k ^ 2 * μ.real W ^ 2) := Dens.area_heavy_le hk fun z hz => hz
  have hTlt : volume.real T < l * (c - a) * ρ ^ 2 := by
    refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) hT) ?_
    have h1 : μ.real W ^ 2 < (ϑ * ρ) ^ 2 := pow_lt_pow_left₀ hM measureReal_nonneg two_ne_zero
    have h2 : (ϑ * ρ) ^ 2 ≤ ϑ * ρ ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    calc 25 * π / k ^ 2 * μ.real W ^ 2 < 25 * π / k ^ 2 * (ϑ * ρ ^ 2) := mul_lt_mul_of_pos_left (h1.trans_le h2) (by positivity)
      _ = 25 * π / k ^ 2 * ϑ * ρ ^ 2 := by ring
      _ ≤ l * (c - a) * ρ ^ 2 := mul_le_mul_of_nonneg_right hϑ3 (sq_nonneg _)
  obtain ⟨z, hzS, hzT, hzc⟩ : ∃ z ∈ S, z ∉ T ∧ ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ →
      ∃ d', FitsAt R Y o σa (1 / 1000) d' z s ∧ Limit.Near R d' (K.dir i) := by
    by_contra hcon
    push Not at hcon
    have hTtop : volume T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    have hStop : volume S ≠ ⊤ := volume_slab_ne_top x φ _ _ _
    have h1 : volume S ≤ volume (S \ K.E i ∪ T) := by
      refine measure_mono_ae ?_
      filter_upwards [K.fits] with z hz
      intro hzS
      by_contra hz₀
      have hz' : z ∉ S \ K.E i ∧ z ∉ T := not_or.1 hz₀
      have hzE : z ∈ K.E i := by
        by_contra hzE
        exact hz'.1 ⟨hzS, hzE⟩
      obtain ⟨s₀, hs₀, h2⟩ := hz i hzE σa hσa (1 / 1000) (by norm_num)
      obtain ⟨s, hs, hs', h3⟩ := hcon z hzS hz'.2 s₀ hs₀
      obtain ⟨d', hd1, hd2⟩ := h2 s hs hs'
      exact h3 d' hd1 hd2
    have h2 : volume (S \ K.E i) ≠ ⊤ := ne_top_of_le_ne_top hStop (measure_mono Set.sdiff_subset)
    have h3 : volume.real S ≤ volume.real (S \ K.E i) + volume.real T := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add h2 hTtop]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h2, hTtop⟩) (h1.trans (measure_union_le _ _))
    rw [hS, volume_slab x φ (by positivity) (mul_le_mul_of_nonneg_right hac.le hρ.le), ← hS] at h3
    have h4 : 2 * (l * ρ) * (c * ρ - a * ρ) = 2 * (l * (c - a) * ρ ^ 2) := by ring
    rw [h4] at h3
    linarith
  obtain ⟨j, hj, hj'⟩ := hdisk z hzS
  have hfit : FitsAt R Y o σa (min (ε / κ ^ 2) (1 / 1000)) d (y j) (κ * ρ) :=
    hd.mono fun n ⟨oL, hn⟩ => ⟨oL, hn.mono (Set.subset_iUnion₂ (s := fun j (_ : j < N) => disk (R n) (o n) (y j) (κ * ρ)) j hj) (min_le_right _ _) le_rfl⟩
  refine hnear h K i (r := κ * ρ / 2) (by positivity) (hj'.trans ((hy1 j hj).trans hB)) (fun t ht0 ht => ?_) hzc hfit hj' ?_
  · by_contra hcon
    exact hzT ⟨t, ht0, ht, (Metric.closedBall_subset_closedBall ht).trans (hj'.trans (hy1 j hj)), not_lt.1 hcon⟩
  · have h1 : min (ε / κ ^ 2) (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (κ * ρ)), sq_nonneg (κ * ρ)]
theorem collarFits : CollarFits := collarFits_of oneLatticeChain latticeUnique
end
end E99Hoop.Box
end

section -- E99Hoop.Exchange.CollarSmall
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
namespace ColSm
def col (z₀ : R2d) (φ h t : ℝ) : Set R2d := slab z₀ φ (3 / 5 * t) (-(3 * h * t)) (-(h / 2 * t))
theorem disk_sub (z₀ : R2d) (φ : ℝ) {h t u : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) (ht : 0 < t) (h1 : t / 2 ≤ u) (h2 : u ≤ t) :
    Metric.closedBall (z₀ + (-(h * t)) • e (φ + π / 2)) (h * t / 2) ⊆ col z₀ φ h u := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have p0 : pos z₀ φ (z₀ + (-(h * t)) • e (φ + π / 2)) = 0 := by
    rw [pos, add_sub_cancel_left, real_inner_smul_left, inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two, mul_zero]
  have l0 : lvl z₀ φ (z₀ + (-(h * t)) • e (φ + π / 2)) = -(h * t) := by
    rw [lvl, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have p1 := (abs_pos_sub_le z₀ φ z (z₀ + (-(h * t)) • e (φ + π / 2))).trans hz
  have l1 := abs_le.1 ((abs_lvl_sub_le z₀ φ z (z₀ + (-(h * t)) • e (φ + π / 2))).trans hz)
  rw [p0, sub_zero] at p1
  rw [l0] at l1
  have e1 : h * t ≤ 1 / 8 * t := mul_le_mul_of_nonneg_right hh8 ht.le
  have e2 : h * (t / 2) ≤ h * u := mul_le_mul_of_nonneg_left h1 hh.le
  have e3 : h * u ≤ h * t := mul_le_mul_of_nonneg_left h2 hh.le
  refine mem_slab.2 ⟨p1.trans (by linarith), ?_, ?_⟩
  · linarith [l1.1]
  · linarith [l1.2]
def FitsCol (A : ℕ → Finset R2d) (o : ℕ → R2d) (x h σ ε ρ : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (A n : Set R2d)
    (col (o n + radius (A n) • e x) (x - π / 2) h (radius (A n) * ρ)) σ (ε * (radius (A n) * ρ) ^ 2)
theorem good_scale {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {i : L.ι} {x h : ℝ} (hi : HasTrace (L.E i) x)
    (hm : Tendsto (fun r : ℝ => (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 0))
    (hh : 0 < h) (hh8 : h ≤ 1 / 8) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∃ d : ℕ → ℝ, Limit.Near (fun n => radius (A n)) d (L.dir i) ∧ FitsCol A L.o x h σ ε ρ d := by
  obtain ⟨ϑ, hϑ, hc⟩ := Price.collar_of oneLatticeChain latticeUnique (3 / 5) (-(3 * h)) (-(h / 2)) (h / 4) (by norm_num) (by linarith) (by positivity)
    σ hσ ε hε
  obtain ⟨ρ₁, hρ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Price.rim_collar_small hh hh8 hm hi hϑ)
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρ1 => ?_⟩
  have s1 := hsub ⟨hρ, hρ1⟩
  simp only [Set.mem_ofPred_eq] at s1
  obtain ⟨d, h1, h2⟩ := hc A hA L i (e x) (x - π / 2) ρ hρ s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  refine ⟨d, h1, h2.mono fun n ⟨oL, hn⟩ => ⟨oL, ?_⟩⟩
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * (radius (A n) * ρ) := by ring
  have r2 : radius (A n) * (-(3 * h) * ρ) = -(3 * h * (radius (A n) * ρ)) := by ring
  have r3 : radius (A n) * (-(h / 2) * ρ) = -(h / 2 * (radius (A n) * ρ)) := by ring
  rw [r1, r2, r3] at hn
  exact hn
theorem compare : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℕ → Finset R2d}, HoopSeq A → ∀ (o : ℕ → R2d) (x h σ ε ρ ρ' : ℝ) (d d' : ℕ → ℝ), 0 < h → h ≤ 1 / 8 →
    0 ≤ σ → σ ≤ σa → 0 ≤ ε → ε ≤ h ^ 2 / 400 → 0 < ρ → ρ / 2 ≤ ρ' → ρ' ≤ ρ → FitsCol A o x h σ ε ρ d → FitsCol A o x h σ ε ρ' d' →
    ∀ᶠ n in atTop, radius (A n) * ρ * tiltDist (d' n) (d n) ≤ C * (σ / h) := by
  obtain ⟨σa, hσa, Ha, C, hU⟩ := latticeUnique
  refine ⟨σa, hσa, 2 * |C|, by positivity, fun {A} hA o x h σ ε ρ ρ' d d' hh hh8 hσ hσ1 hε0 hε hρ h1 h2 hd hd' => ?_⟩
  have hhρ : 0 < h * ρ / 2 := by positivity
  filter_upwards [hd, hd', hA.radius_top.eventually_gt_atTop 0, hA.radius_top.eventually_ge_atTop (Ha / (h * ρ / 2))] with n ⟨a, ha⟩ ⟨a', ha'⟩ hR hR1
  rw [div_le_iff₀ hhρ] at hR1
  obtain ⟨t, ht⟩ : ∃ t, t = radius (A n) * ρ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = radius (A n) * ρ' := ⟨_, rfl⟩
  rw [← ht] at ha ⊢
  rw [← hu] at ha'
  have ht0 : 0 < t := by rw [ht]; positivity
  have hu1 : t / 2 ≤ u := by
    rw [ht, hu, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 hR.le
  have hu2 : u ≤ t := by
    rw [ht, hu]
    exact mul_le_mul_of_nonneg_left h2 hR.le
  have hH : Ha ≤ h * t / 2 := by
    rw [ht]
    linarith
  have hH0 : 0 < h * t / 2 := by positivity
  have hm : ε * t ^ 2 ≤ (h * t / 2) ^ 2 / 100 := by
    calc ε * t ^ 2 ≤ h ^ 2 / 400 * t ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg _)
      _ = _ := by ring
  have hm' : ε * u ^ 2 ≤ (h * t / 2) ^ 2 / 100 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu2 2) hε0).trans hm
  have key := hU (A n : Set R2d) _ (h * t / 2) σ (d' n) (d n) a' a hH hH0 hσ hσ1 (hA.bare n).1
    (ha'.mono (disk_sub _ _ hh hh8 ht0 hu1 hu2) le_rfl hm') (ha.mono (disk_sub _ _ hh hh8 ht0 (by linarith) le_rfl) le_rfl hm)
  calc t * tiltDist (d' n) (d n) ≤ t * (|C| * σ / (h * t / 2)) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) ht0.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hσ) hH0.le
    _ = 2 * |C| * (σ / h) := by field_simp
theorem step {r ρ ρ' k c q t₁ t₂ t₃ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hq : 0 ≤ q) (h2 : ρ' ≤ q * ρ) (ht1 : 0 ≤ t₁) (h3 : t₁ ≤ t₂ + t₃)
    (hc : r * ρ * t₂ ≤ c) (hk : r * ρ * t₃ ≤ k) : r * ρ' * t₁ ≤ q * (k + c) := by
  calc r * ρ' * t₁ ≤ r * (q * ρ) * t₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr.le) ht1
    _ = q * (r * ρ * t₁) := by ring
    _ ≤ q * (r * ρ * (t₂ + t₃)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hq
    _ ≤ q * (k + c) := mul_le_mul_of_nonneg_left (by linarith) hq
theorem halving {R : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 < R n) {d : ℝ → ℕ → ℝ} {δ : ℕ → ℝ} {ρ₁ c : ℝ} (hρ₁ : 0 < ρ₁) (hc : 0 ≤ c)
    (h0 : Limit.Near R (d ρ₁) δ)
    (hcmp : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ₁ → ρ / 2 ≤ ρ' → ρ' ≤ ρ → ∀ᶠ n in atTop, R n * ρ * tiltDist (d ρ' n) (d ρ n) ≤ c) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₂ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₂ → ∀ᶠ n in atTop, R n * ρ * tiltDist (d ρ n) (δ n) ≤ 2 * c + η := by
  obtain ⟨K, hK⟩ := h0
  obtain ⟨k, hk⟩ : ∃ k, k = ρ₁ * |K| := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hp : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  have hp1 : ∀ j : ℕ, ((1 : ℝ) / 2) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hj : ∀ j : ℕ, ∀ᶠ n in atTop, R n * ((1 / 2) ^ j * ρ₁) * tiltDist (d ((1 / 2) ^ j * ρ₁) n) (δ n) ≤ (1 / 2) ^ j * k + c := by
    intro j
    induction j with
    | zero =>
      filter_upwards [hK] with n hn
      rw [pow_zero, one_mul, one_mul]
      have h1 : R n * tiltDist (d ρ₁ n) (δ n) ≤ |K| := hn.trans (le_abs_self K)
      have h2 := mul_le_mul_of_nonneg_left h1 hρ₁.le
      rw [← hk] at h2
      linarith
    | succ j ih =>
      have h1 : ((1 : ℝ) / 2) ^ (j + 1) * ρ₁ = 1 / 2 * ((1 / 2) ^ j * ρ₁) := by rw [pow_succ]; ring
      have h2 : 0 < ((1 : ℝ) / 2) ^ j * ρ₁ := mul_pos (hp j) hρ₁
      filter_upwards [ih, hR, hcmp ((1 / 2) ^ j * ρ₁) ((1 / 2) ^ (j + 1) * ρ₁) h2 (mul_le_of_le_one_left hρ₁.le (hp1 j)) (by linarith) (by linarith)]
        with n i1 i2 i3
      refine (step i2 h2 (by norm_num) h1.le (tiltDist_nonneg _ _) (tiltDist_triangle _ _ _) i3 i1).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < η / (k + 1) by positivity) (show (1 : ℝ) / 2 < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hJ
  refine ⟨(1 / 2) ^ J * ρ₁, mul_pos (hp J) hρ₁, fun ρ hρ hρJ => ?_⟩
  have hx1 : ρ / ρ₁ ≤ (1 / 2) ^ J := (div_le_iff₀ hρ₁).2 hρJ
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hρ₁) (hx1.trans (hp1 J)) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hJj : J ≤ j := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 (hj1.trans_le hx1))
  rw [lt_div_iff₀ hρ₁, pow_succ] at hj1
  rw [div_le_iff₀ hρ₁] at hj2
  have h2 : 0 < ((1 : ℝ) / 2) ^ j * ρ₁ := mul_pos (hp j) hρ₁
  filter_upwards [hj j, hR, hcmp ((1 / 2) ^ j * ρ₁) ρ h2 (mul_le_of_le_one_left hρ₁.le (hp1 j)) (by linarith) hj2] with n i1 i2 i3
  refine (step i2 h2 zero_le_one (by linarith) (tiltDist_nonneg _ _) (tiltDist_triangle _ _ _) i3 i1).trans ?_
  have h3 : ((1 : ℝ) / 2) ^ j * k ≤ (1 / 2) ^ J * k := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJj) hk0
  have h4 := hp J
  linarith
end ColSm
open ColSm
theorem collarSmall : CollarSmall := by
  obtain ⟨σa, hσa, C, hC, hcmp⟩ := compare
  intro h hh hh8 A hA L i
  filter_upwards [Price.inner_mass_zero L.μ] with x hm hi κ hκ
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = min κ (min σa (κ * h / (4 * (C + 1)))) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min κ (h ^ 2 / 400) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; exact lt_min hκ (lt_min hσa (by positivity))
  have hε : 0 < ε := by rw [hεd]; exact lt_min hκ (by positivity)
  have hσ1 : σ ≤ κ := by rw [hσd]; exact min_le_left _ _
  have hσ2 : σ ≤ σa := by rw [hσd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ3 : σ ≤ κ * h / (4 * (C + 1)) := by rw [hσd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ κ := by rw [hεd]; exact min_le_left _ _
  have hε2 : ε ≤ h ^ 2 / 400 := by rw [hεd]; exact min_le_right _ _
  have hc : C * (σ / h) ≤ κ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hσ3
    rw [← mul_div_assoc, div_le_iff₀ hh]
    nlinarith
  obtain ⟨ρ₁, hρ₁, hgood⟩ := good_scale hA L hi hm hh hh8 hσ hε
  choose! d hd1 hd2 using hgood
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := halving (hA.radius_top.eventually_gt_atTop 0) (d := d) hρ₁ (mul_nonneg hC (by positivity)) (hd1 ρ₁ hρ₁ le_rfl)
    (fun ρ ρ' h1 h2 h3 h4 => hcmp hA L.o x h σ ε ρ ρ' (d ρ) (d ρ') hh hh8 hσ.le hσ2 hε.le hε2 h1 h3 h4 (hd2 ρ h1 h2)
      (hd2 ρ' (by linarith) (h4.trans h2))) (show 0 < κ / 2 by positivity)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hρ₁ hρ₂)] with ρ hρ
  filter_upwards [hd2 ρ hρ.1 (hρ.2.trans (min_le_left _ _)), hsmall ρ hρ.1 (hρ.2.trans (min_le_right _ _))] with n ⟨oL, h1⟩ h2
  exact ⟨d ρ n, oL, h1.mono subset_rfl hσ1 (mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)), by linarith⟩
end
end E99Hoop.Exchange
end
