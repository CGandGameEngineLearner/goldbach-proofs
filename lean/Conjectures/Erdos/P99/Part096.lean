import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part075
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093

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

section -- E99Hoop.Rim.Example
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace Ex
noncomputable section
structure Cand (B : Finset R2d) {k : ℕ} (v : ZMod k → R2d) (M : Set R2d) (A : Finset R2d) : Prop where
  corners : B ⊆ A
  part : M ⊆ A
  sub : (A : Set R2d) ⊆ hull B
  far : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q ∨ ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1))
variable {A B : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {M : Set R2d}
theorem Cand.sep (h : Cand B v M A) (hB : Hoop B k v) : Sep (A : Set R2d) := by
  intro p hp q hq hpq
  rcases h.far p hp q hq hpq with h1 | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h1.le
  · exact (hB.side i).ge
  · rw [dist_comm]
    exact (hB.side i).ge
theorem Cand.hull_eq (h : Cand B v M A) : hull A = hull B :=
  Set.Subset.antisymm (convexHull_min h.sub (convex_convexHull ℝ _)) (convexHull_mono (Finset.coe_subset.2 h.corners))
theorem Cand.corner_or (h : Cand B v M A) (hB : Hoop B k v) {p : R2d} (hp : p ∈ A) : (∃ i, v i = p) ∨ p ∈ interior (hull B) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨i, hi⟩ := hB.frontier_hull (z := p) ⟨subset_closure (h.sub hp), h2⟩
  have key : ∀ j, 1 < dist p (v j) := by
    intro j
    rcases h.far p hp (v j) (h.corners (hB.mem j)) (fun h0 => h1 j h0.symm) with h3 | ⟨l, ⟨h3, -⟩ | ⟨-, h3⟩⟩
    · exact h3
    · exact absurd h3.symm (h1 _)
    · exact absurd h3.symm (h1 _)
  have h3 := dist_add_dist_of_mem_segment hi
  have h4 := key i
  have h5 := key (i + 1)
  rw [hB.side i, dist_comm (v i) p] at h3
  linarith
theorem Cand.hoop (h : Cand B v M A) (hB : Hoop B k v) : Hoop A k v := by
  have hdiam : Metric.diam (A : Set R2d) = Metric.diam (B : Set R2d) := by
    rw [← convexHull_diam (A : Set R2d), ← convexHull_diam (B : Set R2d)]
    exact congrArg Metric.diam h.hull_eq
  refine ⟨h.sep hB, hB.three, hB.inj, fun i => h.corners (hB.mem i), hB.side, fun i p hp h1 h2 => ?_, fun i => ?_, fun p hp q hq hpq => ?_⟩
  · rcases h.corner_or hB hp with ⟨j, rfl⟩ | h3
    · exact hB.left i _ (hB.mem j) h1 h2
    · exact hB.mem_interior_iff.1 h3 i
  · obtain ⟨p, hp, hd⟩ := hB.partner i
    exact ⟨p, h.corners hp, by rw [hd, hdiam]⟩
  · have hne : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      exact zero_ne_one hpq
    rcases h.far p hp q hq hne with h1 | h1
    · exact absurd hpq h1.ne'
    · exact h1
theorem exists_fill (hB : Hoop B k v) (hBv : ∀ p ∈ B, ∃ i, v i = p) (hM : ∀ x ∈ M, Metric.closedBall x 2 ⊆ hull B)
    (hMs : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → 1 < dist x y) :
    ∃ A : Finset R2d, Hoop A k v ∧ hull A = hull B ∧ M ⊆ A ∧ ∀ x ∈ hull A, ∃ y ∈ A, dist x y ≤ 1 := by
  classical
  have hbd : Bornology.IsBounded (hull B) := (B.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hMB : M ⊆ hull B := fun x hx => hM x hx (Metric.mem_closedBall_self (by norm_num))
  have hMfin : M.Finite := by
    have h1 : Sep M := fun p hp q hq hpq => (hMs p hp q hq hpq).le
    have h2 := h1.finite_inter hbd
    rwa [Set.inter_eq_left.2 hMB] at h2
  have hcM : ∀ x ∈ M, ∀ i, 1 < dist x (v i) := by
    intro x hx i
    by_contra hc
    have h1 := hB.segment_subset_frontier i (left_mem_segment ℝ _ _)
    refine h1.2 (interior_mono (Metric.ball_subset_closedBall.trans (hM x hx)) ?_)
    rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_comm]
    linarith
  have h0 : Cand B v M (B ∪ hMfin.toFinset) := by
    refine ⟨Finset.subset_union_left, fun x hx => ?_, fun x hx => ?_, fun p hp q hq hpq => ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (hMfin.mem_toFinset.2 hx))
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h1 | h1
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 h1)
      · exact hMB (hMfin.mem_toFinset.1 h1)
    · rcases Finset.mem_union.1 hp with h1 | h1 <;> rcases Finset.mem_union.1 hq with h2 | h2
      · by_cases h3 : dist p q = 1
        · exact Or.inr (hB.only p h1 q h2 h3)
        · exact Or.inl (lt_of_le_of_ne (hB.sep p h1 q h2 hpq) (Ne.symm h3))
      · obtain ⟨i, rfl⟩ := hBv p h1
        rw [dist_comm]
        exact Or.inl (hcM q (hMfin.mem_toFinset.1 h2) i)
      · obtain ⟨i, rfl⟩ := hBv q h2
        exact Or.inl (hcM p (hMfin.mem_toFinset.1 h1) i)
      · exact Or.inl (hMs p (hMfin.mem_toFinset.1 h1) q (hMfin.mem_toFinset.1 h2) hpq)
  obtain ⟨R, hR0, hR⟩ := hbd.subset_closedBall_lt 0 0
  have hcard : ∀ A : Finset R2d, Cand B v M A → A.card ≤ ⌊4 * (2 * R + 1) * (2 * R + 1)⌋₊ := by
    intro A hA
    apply Nat.le_floor
    refine Rep.card_le (hA.sep hB) (a := -R) (b := -R) (A := 2 * R) (B := 2 * R) (by linarith) (by linarith) fun p hp => ?_
    have h1 := hR (hA.sub hp)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : p 0 ^ 2 + p 1 ^ 2 ≤ R ^ 2 := by
      rw [← norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := abs_le.1 (abs_le_of_sq_le_sq (show p 0 ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (p 1)]) hR0.le)
    have h4 := abs_le.1 (abs_le_of_sq_le_sq (show p 1 ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg (p 0)]) hR0.le)
    refine ⟨h3.1, by linarith [h3.2], h4.1, by linarith [h4.2]⟩
  have hne : {n : ℕ | ∃ A, Cand B v M A ∧ A.card = n}.Nonempty := ⟨_, _, h0, rfl⟩
  have hbb : BddAbove {n : ℕ | ∃ A, Cand B v M A ∧ A.card = n} := by
    refine ⟨⌊4 * (2 * R + 1) * (2 * R + 1)⌋₊, ?_⟩
    rintro n ⟨A, hA, rfl⟩
    exact hcard A hA
  obtain ⟨A, hA, hAn⟩ := Nat.sSup_mem hne hbb
  have hmax : ∀ A', Cand B v M A' → A'.card ≤ A.card := fun A' hA' => by
    rw [hAn]
    exact le_csSup hbb ⟨A', hA', rfl⟩
  refine ⟨A, hA.hoop hB, hA.hull_eq, hA.part, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxA : x ∉ A := fun h1 => by
    have := hcon x h1
    rw [dist_self] at this
    linarith
  have h1 : Cand B v M (insert x A) := by
    refine ⟨hA.corners.trans (Finset.subset_insert _ _), hA.part.trans (Finset.coe_subset.2 (Finset.subset_insert _ _)), fun y hy => ?_, fun p hp q hq hpq => ?_⟩
    · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | h2
      · rw [← hA.hull_eq]
        exact hx
      · exact hA.sub h2
    · rcases Finset.mem_insert.1 hp with rfl | h2 <;> rcases Finset.mem_insert.1 hq with rfl | h3
      · exact absurd rfl hpq
      · exact Or.inl (hcon q h3)
      · rw [dist_comm]
        exact Or.inl (hcon p h2)
      · exact hA.far p h2 q h3 hpq
  have h2 := hmax _ h1
  rw [Finset.card_insert_of_notMem hxA] at h2
  omega
theorem cover_lat (θ : ℝ) (x : R2d) : ∃ u ∈ latVec θ, dist x u ≤ 87 / 100 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' x
  set α := ori (e (θ + π / 3)) 0 x / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) x / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨(round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)) = (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)) ^ 2 ≤ 3 / 4 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2), sq_nonneg (α - round α - (β - round β))]
  exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
structure Filled (A : Finset R2d) (θ δ : ℝ) : Prop where
  sep : Sep (A : Set R2d)
  pos : 0 < δ
  small : δ ≤ 1 / 1000
  part : ∀ u ∈ latVec θ, Metric.closedBall ((1 + δ) • u) 2 ⊆ hull A → (1 + δ) • u ∈ A
variable {θ δ : ℝ}
theorem Filled.deep (h : Filled A θ δ) {y : R2d} (hy : y ∈ A) (hd : Metric.closedBall y (29 / 10) ⊆ hull A) : ∃ u ∈ latVec θ, y = (1 + δ) • u := by
  have h0 := h.pos
  have h1 := h.small
  obtain ⟨u, hu, hd1⟩ := cover_lat θ ((1 + δ)⁻¹ • y)
  have h2 : dist y ((1 + δ) • u) ≤ 9 / 10 := by
    have e1 : y - (1 + δ) • u = (1 + δ) • ((1 + δ)⁻¹ • y - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    rw [dist_eq_norm, e1, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by linarith)]
    nlinarith [dist_nonneg (x := (1 + δ)⁻¹ • y) (y := u)]
  refine ⟨u, hu, h.sep.eq_of_dist_lt hy (Finset.mem_coe.2 (h.part u hu ?_)) (by linarith)⟩
  exact (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)).trans hd
theorem Filled.match_at (h : Filled A θ δ) {y₀ : R2d} (hy₀ : y₀ ∈ A) (hd : Metric.closedBall y₀ (59 / 10) ⊆ hull A) : Match A θ y₀ (4 * δ) := by
  have h0 := h.pos
  have h1 := h.small
  obtain ⟨u₀, hu₀, e0⟩ := h.deep hy₀ ((Metric.closedBall_subset_closedBall (by norm_num)).trans hd)
  refine ⟨by linarith, fun y hy hyd => ?_, fun x hx hxd => ?_⟩
  · obtain ⟨u, hu, e1⟩ := h.deep hy ((Metric.closedBall_subset_closedBall' (by linarith)).trans hd)
    refine ⟨y₀ + (u - u₀), add_mem_unitLattice (self_mem_unitLattice _ _) (sub_mem hu hu₀), ?_⟩
    have e2 : y - y₀ = (1 + δ) • (u - u₀) := by rw [e0, e1, smul_sub]
    have e3 : y - (y₀ + (u - u₀)) = δ • (u - u₀) := by
      rw [← sub_sub, e2]
      module
    rw [dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg (by linarith)] at hyd
    rw [dist_eq_norm, e3, norm_smul, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg (u - u₀)]
  · rw [mem_unitLattice_iff_sub] at hx
    rw [dist_eq_norm] at hxd
    have e1 : (1 + δ) • (u₀ + (x - y₀)) = y₀ + (1 + δ) • (x - y₀) := by
      rw [smul_add, ← e0]
    refine ⟨(1 + δ) • (u₀ + (x - y₀)), h.part _ (add_mem hu₀ hx) ?_, ?_⟩
    · refine (Metric.closedBall_subset_closedBall' ?_).trans hd
      rw [e1, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (x - y₀)]
    · have e2 : y₀ + (1 + δ) • (x - y₀) - x = δ • (x - y₀) := by module
      rw [e1, dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [norm_nonneg (x - y₀)]
theorem exF_le {T : Finset R2d} {a p q : R2d} {σ : ℝ} (hT : TriOf T a p q) {n : ℕ} (hσ : σ ≤ 1) (hp : dist p (nbr θ a n) ≤ σ) (hq : dist q (nbr θ a (n + 1)) ≤ σ) :
    exF T ≤ 2 * σ := by
  have hσ0 : 0 ≤ σ := dist_nonneg.trans hp
  rw [exF, triVol_eq hT.1, triArea_eq_ori, abs_of_pos hT.2]
  rw [dist_eq_norm] at hp hq
  have e1 : p - a = e (θ + n * (π / 3)) + (p - nbr θ a n) := by
    rw [nbr]
    abel
  have e2 : q - a = e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3)) + (q - nbr θ a (n + 1)) := by
    rw [nbr]
    abel
  have e3 : cross (e (θ + n * (π / 3))) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))) = √3 / 2 := by
    rw [cross_e_e, ← Real.sin_pi_div_three]
    congr 1
    push_cast
    ring
  have c1 := (le_abs_self _).trans (abs_cross_le (e (θ + n * (π / 3))) (q - nbr θ a (n + 1)))
  have c2 := (le_abs_self _).trans (abs_cross_le (p - nbr θ a n) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))))
  have c3 := (le_abs_self _).trans (abs_cross_le (p - nbr θ a n) (q - nbr θ a (n + 1)))
  rw [norm_e, one_mul] at c1
  rw [norm_e, mul_one] at c2
  have c4 : ‖p - nbr θ a n‖ * ‖q - nbr θ a (n + 1)‖ ≤ σ * 1 := mul_le_mul hp (hq.trans hσ) (norm_nonneg _) hσ0
  have e4 : ori a p q = √3 / 2 + cross (e (θ + n * (π / 3))) (q - nbr θ a (n + 1)) + cross (p - nbr θ a n) (e (θ + ((n + 1 : ℕ) : ℝ) * (π / 3))) +
      cross (p - nbr θ a n) (q - nbr θ a (n + 1)) := by
    rw [ori, e1, e2, cross_add_left, cross_add_right, cross_add_right, e3]
    ring
  rw [e4]
  linarith
theorem ball_of_depth {z : R2d} {r : ℝ} (hz : z ∈ hull A) (hr : r < depth A z) : Metric.closedBall z r ⊆ hull A := by
  intro w hw
  by_contra hc
  have h1 := Rim.depth_le hz hc
  rw [Metric.mem_closedBall, dist_comm] at hw
  linarith
theorem Filled.exF_le (h : Filled A θ δ) {𝒯 : Finset (Finset R2d)} (hd : IsDelaunay A 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {T : Finset R2d} (hT : T ∈ 𝒯)
    (h8 : 8 ≤ depth A (centroid T)) : exF T ≤ 8 * δ := by
  have h0 := h.pos
  have h1 := h.small
  have h2 := hd.triple T hT
  obtain ⟨y₀, hy₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [h2.2.1]; norm_num)
  have hc := Price.centroid_mem_hull h2.2.1
  have h3 := (ha T hT).dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy₀)) hc
  have h4 : Metric.closedBall y₀ (59 / 10) ⊆ hull A :=
    (Metric.closedBall_subset_closedBall' (by linarith)).trans
      (ball_of_depth (r := 79 / 10) (convexHull_mono (Finset.coe_subset.2 h2.1) hc) (by linarith))
  have hm := h.match_at (h2.1 hy₀) h4
  obtain ⟨n, -, p, q, h5, h6, h7⟩ := (hd.dtri hT).triangle_at_site hm (by rw [dist_self]; linarith) hy₀ (ha T hT)
  have := Ex.exF_le h5 (by linarith) h6 h7
  linarith
theorem Filled.fits (h : Filled A θ δ) {R ε : ℝ} (hR : ∀ z ∈ hull A, ‖z‖ ≤ R) (hδ : δ * R ≤ ε) (hδ1 : δ * R ≤ 1) :
    Fits (unitLattice θ 0) (A : Set R2d) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 := by
  have h0 := h.pos
  refine ⟨∅, ∅, by simp, by simp, ?_, ?_⟩
  · rintro y ⟨hy, hy1, hy2⟩ -
    obtain ⟨u, hu, e1⟩ := h.deep hy (ball_of_depth hy1 (by linarith))
    refine ⟨u, by rw [mem_unitLattice_iff_sub, sub_zero]; exact hu, ?_⟩
    have h1 : ‖u‖ ≤ R := by
      refine le_trans ?_ (hR y hy1)
      rw [e1, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg u]
    have e2 : y - u = δ • u := by
      rw [e1]
      module
    rw [dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left h1 h0.le).trans hδ
  · rintro x ⟨hx, hx1, hx2⟩ -
    rw [mem_unitLattice_iff_sub, sub_zero] at hx
    have e2 : dist x ((1 + δ) • x) ≤ δ * R := by
      have e3 : x - (1 + δ) • x = -(δ • x) := by module
      rw [dist_eq_norm, e3, norm_neg, norm_smul, Real.norm_of_nonneg h0.le]
      exact mul_le_mul_of_nonneg_left (hR x hx1) h0.le
    refine ⟨(1 + δ) • x, Finset.mem_coe.2 (h.part x hx ?_), e2.trans hδ⟩
    exact (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)).trans (ball_of_depth (r := 4) hx1 (by linarith))
theorem Filled.exIn_le (h : Filled A θ δ) {𝒯 : Finset (Finset R2d)} (hd : IsDelaunay A 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {R ε : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ hull A, ‖z‖ ≤ R) (hδ : 8 * (R + 2) ^ 2 * (8 * δ) ≤ ε) : exIn 𝒯 {z | 8 ≤ depth A z} ≤ ε := by
  classical
  have h0 := h.pos
  have h1 : (𝒯.card : ℝ) ≤ 8 * (R + 2) ^ 2 := by
    refine hd.card_meeting_le (Finset.Subset.refl _) (z := 0) hR0 ha fun T hT => ?_
    have h2 := hd.triple T hT
    have h3 := Price.centroid_mem_hull h2.2.1
    refine ⟨_, h3, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR _ (convexHull_mono (Finset.coe_subset.2 h2.1) h3)
  unfold exIn
  refine le_trans (Finset.sum_le_card_nsmul _ _ (8 * δ) fun T hT => ?_) ?_
  · rw [Finset.mem_filter] at hT
    exact h.exF_le hd ha hT.1 hT.2
  · rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hδ
    exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) h1
def regα (k : ℕ) (i : ℤ) : ℝ := th k * (2 * i + 1) + π / 2
theorem e_sub_e (x y : ℝ) : e y - e x = (2 * Real.sin ((y - x) / 2)) • e ((x + y) / 2 + π / 2) := by
  apply ext2
  · simp only [PiLp.sub_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul, Real.cos_add_pi_div_two]
    rw [Real.cos_sub_cos, add_comm y x]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul, Real.sin_add_pi_div_two]
    rw [Real.sin_sub_sin, add_comm y x]
theorem isAngles_reg {k : ℕ} (hk : 3 ≤ k) : IsAngles k (regV k) (regα k) := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [regV_int hk, regV_int hk, ← smul_sub, e_sub_e, smul_smul]
    have e1 : (2 * th k * ((i + 1 : ℤ) : ℝ) - 2 * th k * i) / 2 = th k := by
      push_cast
      ring
    have e2 : (2 * th k * (i : ℝ) + 2 * th k * ((i + 1 : ℤ) : ℝ)) / 2 + π / 2 = regα k i := by
      rw [regα]
      push_cast
      ring
    rw [e1, e2, inv_mul_cancel₀ (by positivity), one_smul]
  · simp only [regα]
    push_cast
    linarith
  · simp only [regα]
    push_cast
    linarith [pi_pos]
  · simp only [regα]
    push_cast
    linear_combination 2 * th_mul hk
theorem le_diam_reg {k : ℕ} (hk : 3 ≤ k) : (k : ℝ) / 7 ≤ Real.cos (th k / 2) / Real.sin (th k) := by
  have h0 := th_pos hk
  have h1 := th_le hk
  have hs := sin_th_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 := Real.sin_le h0.le
  have h3 := Real.one_sub_sq_div_two_le_cos (x := th k / 2)
  have h4 : (1 : ℝ) / 2 ≤ Real.cos (th k / 2) := by nlinarith [Real.pi_lt_d4]
  rw [div_le_div_iff₀ (by norm_num) hs]
  have h5 : (k : ℝ) * Real.sin (th k) ≤ π := by
    rw [← th_mul hk, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hk0.le
  linarith [Real.pi_lt_d4]
theorem exists_filled_reg {k : ℕ} (hodd : Odd k) (hk : 2800 ≤ k) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset R2d) (H : RimData A), H.k = k ∧ (∀ i, H.c i = regV k (i : ZMod k)) ∧ (∀ i, H.α i = th k * (2 * i + 1) + π / 2) ∧
      H.D = Real.cos (th k / 2) / Real.sin (th k) ∧ Fits (unitLattice θ 0) (A : Set R2d) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 ∧
      exIn H.tri {z | 8 ≤ depth A z} ≤ ε ∧ ∀ T ∈ H.tri, 8 ≤ depth A (centroid T) → exF T ≤ ε := by
  have hk3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hs := sin_th_pos hk3
  set R := (2 * Real.sin (th k))⁻¹ with hR
  have hR0 : 0 < R := by positivity
  set B := corners (regV k) with hBdef
  have hB : Hoop B k (regV k) := hoop_reg hk3 hodd
  have hRB : ∀ z ∈ hull B, ‖z‖ ≤ R := by
    intro z hz
    have h1 : hull B ⊆ Metric.closedBall 0 R := by
      refine convexHull_min (fun x hx => ?_) (convex_closedBall 0 _)
      obtain ⟨i, rfl⟩ := mem_corners.1 (Finset.mem_coe.1 hx)
      rw [Metric.mem_closedBall, dist_zero_right, regV, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
    have h2 := h1 hz
    rwa [Metric.mem_closedBall, dist_zero_right] at h2
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ δ * R ≤ ε ∧ δ * R ≤ 1 ∧ 8 * (R + 2) ^ 2 * (8 * δ) ≤ ε := by
    refine ⟨min (1 / 1000) (min (ε / R) (min (1 / R) (ε / (64 * (R + 2) ^ 2)))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ hR0]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ hR0]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · have h1 : min (1 / 1000) (min (ε / R) (min (1 / R) (ε / (64 * (R + 2) ^ 2)))) ≤ ε / (64 * (R + 2) ^ 2) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  obtain ⟨A, hA, hAB, hMA, hcov⟩ := exists_fill (M := {x | ∃ u ∈ latVec θ, x = (1 + δ) • u ∧ Metric.closedBall x 2 ⊆ hull B}) hB (fun p hp => mem_corners.1 hp)
    (by rintro x ⟨u, -, -, h1⟩; exact h1) (by
      rintro x ⟨u, hu, rfl, -⟩ y ⟨w, hw, rfl, -⟩ hne
      have h1 : u - w ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.1 h0])
      have h2 := one_le_norm_of_mem_latVec (sub_mem hu hw) h1
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith)
  have hF : Filled A θ δ := by
    refine ⟨fun p hp q hq hpq => hA.sep p hp q hq hpq, hδ0, hδ1, fun u hu h1 => hMA ⟨u, hu, rfl, ?_⟩⟩
    rwa [← hAB]
  have hdiam : Metric.diam (A : Set R2d) = Metric.diam (B : Set R2d) := by
    rw [← convexHull_diam (A : Set R2d), ← convexHull_diam (B : Set R2d)]
    exact congrArg Metric.diam hAB
  have hdiam2 : Metric.diam (A : Set R2d) = Real.cos (th k / 2) / Real.sin (th k) := by rw [hdiam, hBdef, diam_reg hk3 hodd]
  have hbig : 400 ≤ Metric.diam (A : Set R2d) := by
    rw [hdiam2]
    refine le_trans ?_ (le_diam_reg hk3)
    have : (2800 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsmall : SmallDisk A := by
    have h1 := smallDisk_reg hk3 hodd
    unfold SmallDisk Erdos99Lean.hullRadius at h1 ⊢
    rw [hdiam, show convexHull ℝ (A : Set R2d) = convexHull ℝ (B : Set R2d) from hAB]
    exact h1
  have hα := isAngles_reg hk3
  obtain ⟨o, ho⟩ := hA.exists_roundAt hsmall hbig
  obtain ⟨φ, hφ⟩ := ho.exists_polar hA hα hbig
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay hA.interior_nonempty
  have hadm : ∀ T ∈ 𝒯, AdmissibleF T := by
    refine (h𝒯.admissible_of_short_sides hF.sep (fun x hx => ?_) hcov).1
    obtain ⟨i, hi⟩ := hA.frontier_hull hx
    exact ⟨_, hA.mem i, _, hA.mem (i + 1), hi, (hA.side i).le⟩
  have hRA : ∀ z ∈ hull A, ‖z‖ ≤ R := fun z hz => hRB z (by rwa [← hAB])
  refine ⟨A, ⟨k, regV k, regα k, o, φ, 𝒯, hA, hα, ho, hφ, hbig, h𝒯, hadm⟩, rfl, fun i => rfl, fun i => rfl, hdiam2, hF.fits hRA hδ2 hδ3,
    hF.exIn_le h𝒯 hadm hR0.le hRA hδ4, fun T hT h8 => (hF.exF_le h𝒯 hadm hT h8).trans ?_⟩
  refine le_trans ?_ hδ4
  have h1 : 1 ≤ 8 * (R + 2) ^ 2 := by nlinarith
  nlinarith
theorem exists_filled (θ L₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset R2d) (H : RimData A) (p : R2d), L₀ ≤ H.D ∧ (∀ i, H.α i = H.α 0 + 2 * π * i / H.k) ∧
      Fits (unitLattice θ p) (A : Set R2d) {z | z ∈ hull A ∧ 5 ≤ depth A z} ε 0 ∧ exIn H.tri {z | 8 ≤ depth A z} ≤ ε ∧
      ∀ T ∈ H.tri, 8 ≤ depth A (centroid T) → exF T ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (7 * L₀)
  have hk : 2800 ≤ 2 * (m + 1400) + 1 := by omega
  obtain ⟨A, H, h1, -, h3, h4, h5, h6, h7⟩ := exists_filled_reg (k := 2 * (m + 1400) + 1) ⟨m + 1400, rfl⟩ hk θ hε
  refine ⟨A, H, 0, ?_, fun i => ?_, h5, h6, h7⟩
  · have h8 := le_diam_reg (k := 2 * (m + 1400) + 1) (by omega)
    rw [h4]
    refine le_trans ?_ h8
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [h3, h3, h1, th]
    push_cast
    ring
end
end Ex
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.LongBands
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Lg
open Rim Price
noncomputable section
variable {A : Finset R2d} (H : RimData A)
theorem band_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) {lo hi lo' hi' : ℝ} (h3 : lo' ≤ lo) (h4 : hi ≤ hi') :
    H.band a' N' lo hi ⊆ H.band a N lo' hi' := by
  rintro z ⟨hz, ⟨ρ, hρ, ψ, h5, h6, h7⟩, h8, h9⟩
  exact ⟨hz, ⟨ρ, hρ, ψ, (H.φ_mono.monotone h1).trans_lt h5, h6.trans (H.φ_mono.monotone h2), h7⟩, h3.trans h8, h9.trans h4⟩
theorem angle_lt_one {a b : ℤ} (hab : a ≤ b) (h : (b : ℝ) - a ≤ H.D / 100) : H.φ b - H.φ a < 1 := by
  have h1 := (St.angle_bounds H hab).2
  have hD := St.D_pos H
  refine h1.trans_lt ?_
  rw [div_lt_one hD]
  linarith
theorem band_disj {a a' b : ℤ} {N N' : ℕ} (h0 : a + N ≤ a') (h1 : a' + N' ≤ b) (hb : (b : ℝ) - a ≤ H.D / 100) {lo hi lo' hi' : ℝ} {z : R2d}
    (hz : z ∈ H.band a N lo hi) : z ∉ H.band a' N' lo' hi' := by
  rintro ⟨-, ⟨ρ', hρ', ψ', h2, h3, h4⟩, -⟩
  obtain ⟨-, ⟨ρ, hρ, ψ, h5, h6, h7⟩, -⟩ := hz
  have hlt := angle_lt_one H (show a ≤ b by omega) hb
  have g1 := H.φ_mono.monotone h0
  have g2 := H.φ_mono.monotone h1
  have h8 : ρ • e ψ = ρ' • e ψ' := add_left_cancel (h7.symm.trans h4)
  have h9 := congrArg norm h8
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le] at h9
  rw [h9] at h8
  have h10 := eq_of_e_eq (smul_right_injective R2d hρ'.ne' h8) (by
    rw [abs_lt]
    have := Real.pi_gt_three
    constructor <;> linarith)
  linarith
theorem mem_radius {i : ℤ} {t : ℝ} (ht : 0 ≤ t) (h : H.o + t • e (H.φ i) ∈ hull A) : H.o + t • e (H.φ i) ∈ segment ℝ H.o (H.c i) := by
  have hc := H.c_polar i
  set R := ‖H.c i - H.o‖ with hR
  have hD := H.D_ge
  have hR0 : 0 < R := by have := St.radius_lo H i; linarith
  have hci : H.c i = H.o + R • e (H.φ i) := by rw [← hc]; abel
  by_cases htR : t ≤ R
  · refine (segment_eq_image' ℝ H.o (H.c i)).symm ▸ ⟨t / R, ⟨by positivity, (div_le_one hR0).2 htR⟩, ?_⟩
    simp only
    rw [hc, smul_smul, div_mul_cancel₀ _ hR0.ne']
  · rw [not_le] at htR
    exfalso
    have hint : H.o ∈ interior (hull A) := by
      refine mem_interior.2 ⟨Metric.ball H.o (445 / 1000 * H.D), Metric.ball_subset_closedBall.trans (St.ball_o H), Metric.isOpen_ball, ?_⟩
      exact Metric.mem_ball_self (by linarith)
    have hseg : H.c i ∈ openSegment ℝ H.o (H.o + t • e (H.φ i)) := by
      have ht0 : 0 < t := hR0.trans htR
      rw [openSegment_eq_image']
      refine ⟨R / t, ⟨by positivity, (div_lt_one ht0).2 htR⟩, ?_⟩
      simp only
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht0.ne', ← hci]
    have h1 := (convex_convexHull ℝ (A : Set R2d)).openSegment_interior_self_subset_interior hint h hseg
    exact (H.c_frontier i).2 h1
theorem infDist_radius_ge {i j : ℤ} {z : R2d} {ρ ψ r : ℝ} (hz : z ∈ hull A) (hρ : 0 < ρ) (hzψ : z = H.o + ρ • e ψ)
    (hord : (H.φ i ≤ H.φ j ∧ H.φ j ≤ ψ ∧ ψ < H.φ i + 1) ∨ (ψ ≤ H.φ j ∧ H.φ j ≤ H.φ i ∧ H.φ i < ψ + 1))
    (h : r ≤ Metric.infDist z (segment ℝ H.o (H.c j))) : r ≤ Metric.infDist z (segment ℝ H.o (H.c i)) := by
  have hne : (segment ℝ H.o (H.c i)).Nonempty := ⟨_, left_mem_segment ℝ _ _⟩
  refine (Metric.le_infDist hne).2 fun w hw => ?_
  have hwK : w ∈ hull A := (convex_convexHull ℝ (A : Set R2d)).segment_subset H.o_mem_hull (H.c_mem_hull i) hw
  obtain ⟨s, hs, hws⟩ : ∃ s : ℝ, 0 ≤ s ∧ w = H.o + s • e (H.φ i) := by
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    refine ⟨θ * ‖H.c i - H.o‖, mul_nonneg hθ.1 (norm_nonneg _), ?_⟩
    simp only
    rw [mul_smul, ← H.c_polar i]
  suffices hq : ∃ q ∈ segment ℝ H.o (H.c j), q ∈ segment ℝ z w by
    obtain ⟨q, hq1, hq2⟩ := hq
    refine h.trans ((Metric.infDist_le_dist_of_mem hq1).trans ?_)
    have h1 := dist_add_dist_of_mem_segment hq2
    have h2 := dist_nonneg (x := q) (y := w)
    linarith
  rcases hs.eq_or_lt with hs0 | hs0
  · refine ⟨w, ?_, right_mem_segment ℝ _ _⟩
    rw [hws, ← hs0, zero_smul, add_zero]
    exact left_mem_segment ℝ _ _
  have hpi := Real.pi_gt_three
  obtain ⟨x, y, u, hx, hy, hu, hxy, hcomb⟩ : ∃ x y u : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 < x + y ∧ u • e (H.φ j) = x • e (H.φ i) + y • e ψ := by
    rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h4 := sin_smul_e (H.φ i) ψ (H.φ j)
      rcases (h1.trans h2).eq_or_lt with h5 | h5
      · refine ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num, ?_⟩
        rw [zero_smul, add_zero, show H.φ j = H.φ i by linarith]
      have a1 : 0 ≤ Real.sin (ψ - H.φ j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have a2 : 0 ≤ Real.sin (H.φ j - H.φ i) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      refine ⟨_, _, _, a1, a2, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_, h4⟩
      by_contra hcon
      have b1 : Real.sin (ψ - H.φ j) = 0 := by linarith
      have b2 : Real.sin (H.φ j - H.φ i) = 0 := by linarith
      rcases h2.eq_or_lt with h6 | h6
      · exact absurd b2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · exact absurd b1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · have h4 := sin_smul_e ψ (H.φ i) (H.φ j)
      rcases (h1.trans h2).eq_or_lt with h5 | h5
      · refine ⟨1, 0, 1, zero_le_one, le_rfl, zero_le_one, by norm_num, ?_⟩
        rw [zero_smul, add_zero, show H.φ j = H.φ i by linarith]
      have a1 : 0 ≤ Real.sin (H.φ i - H.φ j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have a2 : 0 ≤ Real.sin (H.φ j - ψ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      refine ⟨_, _, _, a2, a1, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_, h4.trans (add_comm _ _)⟩
      by_contra hcon
      have b1 : Real.sin (H.φ i - H.φ j) = 0 := by linarith
      have b2 : Real.sin (H.φ j - ψ) = 0 := by linarith
      rcases h2.eq_or_lt with h6 | h6
      · exact absurd b2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · exact absurd b1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  set k := x / s + y / ρ with hk
  have hk0 : 0 < k := by
    rcases hx.eq_or_lt with h1 | h1
    · have : 0 < y := by linarith
      positivity
    · positivity
  have hq : H.o + (u / k) • e (H.φ j) = (y / ρ / k) • z + (x / s / k) • w := by
    have h1 : (y / ρ / k) + (x / s / k) = 1 := by rw [← add_div, add_comm, ← hk, div_self hk0.ne']
    have h2 : (u / k) • e (H.φ j) = (x / k) • e (H.φ i) + (y / k) • e ψ := by
      rw [div_eq_inv_mul, mul_smul, hcomb, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
    rw [hzψ, hws, smul_add, smul_add, smul_smul, smul_smul, h2]
    have h3 : y / ρ / k * ρ = y / k := by field_simp
    have h4 : x / s / k * s = x / k := by field_simp
    rw [h3, h4]
    calc H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) = (1 : ℝ) • H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) := by rw [one_smul]
      _ = (y / ρ / k + x / s / k) • H.o + ((x / k) • e (H.φ i) + (y / k) • e ψ) := by rw [h1]
      _ = _ := by module
  have hqseg : H.o + (u / k) • e (H.φ j) ∈ segment ℝ z w := by
    rw [hq]
    refine ⟨y / ρ / k, x / s / k, by positivity, by positivity, ?_, rfl⟩
    rw [← add_div, add_comm, ← hk, div_self hk0.ne']
  exact ⟨_, mem_radius H (by positivity) ((convex_convexHull ℝ (A : Set R2d)).segment_subset hz hwK hqseg), hqseg⟩
theorem ends_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : (N : ℝ) ≤ H.D / 100) {lo hi : ℝ} {z : R2d} (hz : z ∈ H.band a' N' lo hi)
    (hz' : z ∈ H.ends a' N') : z ∈ H.ends a N := by
  obtain ⟨hzK, ⟨ρ, hρ, ψ, h3, h4, h5⟩, -⟩ := hz
  have hlt := angle_lt_one H (show a ≤ a + N by omega) (by push_cast; linarith)
  have g1 := H.φ_mono.monotone h1
  have g2 := H.φ_mono.monotone h2
  exact ⟨infDist_radius_ge H hzK hρ h5 (Or.inl ⟨g1, h3.le, by linarith⟩) hz'.1, infDist_radius_ge H hzK hρ h5 (Or.inr ⟨h4, g2, by linarith⟩) hz'.2⟩
theorem fits_sub {a a' : ℤ} {N N' : ℕ} (h1 : a ≤ a') (h2 : a' + N' ≤ a + N) (hN : (N : ℝ) ≤ H.D / 100) {lo hi lo' hi' σ m σ' m' θ : ℝ} {p : R2d} (h3 : lo' ≤ lo)
    (h4 : hi ≤ hi') (hσ : σ ≤ σ') (hm : m ≤ m') (h : Fits (unitLattice θ p) (A : Set R2d) (H.band a N lo' hi' ∩ H.ends a N) σ m) :
    Fits (unitLattice θ p) (A : Set R2d) (H.band a' N' lo hi ∩ H.ends a' N') σ' m' :=
  h.mono (fun _ hz => ⟨band_sub H h1 h2 h3 h4 hz.1, ends_sub H h1 h2 hN hz.1 hz.2⟩) hσ hm
theorem exIn_mono (H : RimData A) {U V : Set R2d} (h : U ⊆ V) : exIn H.tri U ≤ exIn H.tri V :=
  E99Hoop.exIn_mono h fun T hT _ => (H.adm T hT).exF_nonneg
theorem exIn_nonneg (H : RimData A) (U : Set R2d) : 0 ≤ exIn H.tri U := exIn_nonneg' H.adm U
theorem level_sum_le (H : RimData A) {κ : Type*} (s : Finset κ) (U : κ → Set R2d) (V : Set R2d) (C : ℕ) (hU : ∀ i ∈ s, U i ⊆ V)
    (hC : ∀ (z : R2d) (t : Finset κ), t ⊆ s → (∀ i ∈ t, z ∈ U i) → t.card ≤ C) : ∑ i ∈ s, exIn H.tri (U i) ≤ C * exIn H.tri V := by
  classical
  unfold exIn
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have h0 := (H.adm T hT).exF_nonneg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hV : centroid T ∈ V
  · rw [if_pos hV]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hC (centroid T) _ (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2)) h0
  · rw [if_neg hV, Finset.filter_eq_empty_iff.2 fun i hi h => hV (hU i hi h)]
    simp
theorem sum_exIn_le (H : RimData A) {κ : Type*} (s : Finset κ) (U : κ → Set R2d) (V : Set R2d) (hU : ∀ i ∈ s, U i ⊆ V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ U i, z ∉ U j) : ∑ i ∈ s, exIn H.tri (U i) ≤ exIn H.tri V := by
  have h := level_sum_le H s U V 1 hU fun z t ht hz => Finset.card_le_one.2 fun i hi j hj => by
    by_contra hij
    exact hd i (ht hi) j (ht hj) hij z (hz i hi) (hz j hj)
  simpa using h
theorem exIn_add_le (H : RimData A) {U V W : Set R2d} (hd : ∀ z ∈ U, z ∉ V) (hU : U ⊆ W) (hV : V ⊆ W) : exIn H.tri U + exIn H.tri V ≤ exIn H.tri W := by
  have h := sum_exIn_le H (Finset.univ : Finset (Fin 2)) ![U, V] W (fun i _ => by fin_cases i <;> simp [hU, hV]) (fun i _ j _ hij z hz => by
    fin_cases i <;> fin_cases j <;> simp at hij hz ⊢
    · exact hd z hz
    · exact fun h => hd z h hz)
  simpa using h
theorem sum_share_le (V : Finset ℤ) {κ : Type*} (s : Finset κ) (b : κ → ℤ) (n : κ → ℕ) (a : ℤ) (N : ℕ) (h1 : ∀ i ∈ s, a ≤ b i ∧ b i + n i ≤ a + N)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i + n i ≤ b j ∨ b j + n j ≤ b i) : ∑ i ∈ s, share V (b i) (n i) ≤ share V a N := by
  classical
  unfold share
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun j hj => ?_
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 hj
    rw [Finset.mem_filter] at hj ⊢
    have := h1 i hi
    exact ⟨hj.1, by omega, by omega⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    have := hd i hi j hj hij
    omega
end
end Lg
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.RimPayWindow
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
namespace Fl
variable {A : Finset R2d} {H : RimData A} {a : ℤ} {N : ℕ}
theorem exists_turns {x y : ℝ} (h : e x = e y) : ∃ q : ℤ, x = y + q * (2 * π) := by
  have h1 : Real.cos (x - y) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨q, by linarith⟩
theorem tilt_turns (x θ : ℝ) (q : ℤ) : tiltDist (x + q * (2 * π)) θ = tiltDist x θ := by
  rw [← tiltDist_add_int x θ (6 * q)]
  congr 1
  push_cast
  ring
theorem tilt_half (x θ : ℝ) : tiltDist (x + π) θ = tiltDist x θ := by
  rw [← tiltDist_add_int x θ 3]
  congr 1
  push_cast
  ring
theorem exists_index {i₀ x y : ℤ} (h : H.c i₀ ∈ sector H.o (H.φ x) (H.φ y)) : ∃ i : ℤ, x < i ∧ i ≤ y ∧ (i : ZMod H.k) = (i₀ : ZMod H.k) := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := h
  have h4 := H.c_polar i₀
  have h5 : H.c i₀ - H.o = ρ • e ψ := by rw [h3, add_sub_cancel_left]
  have h6 : ‖H.c i₀ - H.o‖ = ρ := by rw [h5, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hρ.le]
  rw [h6, h5] at h4
  obtain ⟨q, hq⟩ := exists_turns (smul_right_injective _ hρ.ne' h4)
  have h7 : H.φ (i₀ + H.k * q) = ψ := by
    rw [shift_int H.polar.period, hq]
    ring
  refine ⟨i₀ + H.k * q, H.φ_mono.lt_iff_lt.1 (by rwa [h7]), H.φ_mono.le_iff_le.1 (by rwa [h7]), ?_⟩
  push_cast
  simp
theorem exists_side {κ : ℝ} (hF : Flat H κ a N) {u v : ℕ} (huv : u + v ≤ N) {p : R2d} {β : ℝ} (hp : p ∈ A) (hq : p + e β ∈ A)
    (h1 : u + κ * N ≤ E99Hoop.pos (H.c a) (H.α a) p) (h2 : E99Hoop.pos (H.c a) (H.α a) p ≤ u + v - 1 - κ * N) (h3 : lvl (H.c a) (H.α a) p ≤ N / 5) (hκ : 0 ≤ κ) :
    ∃ i : ℤ, a + u ≤ i ∧ i < a + u + v ∧ ∀ θ, tiltDist β θ = tiltDist (H.α i) θ := by
  have hκN : 0 ≤ κ * N := by positivity
  have hv : 1 ≤ v := by
    have : (0 : ℝ) < v := by linarith
    exact_mod_cast this
  have hpK : p ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hs : p ∈ sector H.o (H.φ (a + u)) (H.φ (a + u + (v - 1 : ℕ))) :=
    (hF.shallow u (v - 1) p (N / 5) (by omega) h1 (by push_cast [Nat.cast_sub hv]; linarith) hpK h3 (by positivity) le_rfl).2.1
  have hd : dist p (p + e β) = 1 := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_e]
  obtain ⟨i, hi | hi⟩ := H.hoop.only p hp _ hq hd
  · obtain ⟨i₀, rfl⟩ := ZMod.intCast_surjective i
    have hc : p = H.c i₀ := hi.1
    rw [hc] at hs
    obtain ⟨j, j1, j2, j3⟩ := exists_index hs
    have h4 : e β = e (H.α j) := by
      rw [← H.c_step j, ← add_sub_cancel_left p (e β), hi.2, hi.1]
      simp only [RimData.c]
      push_cast
      rw [j3]
    obtain ⟨q, hq⟩ := exists_turns h4
    exact ⟨j, by omega, by omega, fun θ => by rw [hq, tilt_turns]⟩
  · obtain ⟨i₀, rfl⟩ := ZMod.intCast_surjective i
    have hc : p = H.c (i₀ + 1) := by
      rw [hi.2]
      simp only [RimData.c]
      push_cast
      rfl
    rw [hc] at hs
    obtain ⟨j, j1, j2, j3⟩ := exists_index hs
    push_cast at j3
    have h4 : e β = e (H.α (j - 1) + π) := by
      rw [e_add_pi, ← H.c_step (j - 1), ← add_sub_cancel_left p (e β), hi.1, hi.2, neg_sub]
      simp only [RimData.c]
      push_cast
      rw [j3, add_sub_cancel_right]
    obtain ⟨q, hq⟩ := exists_turns h4
    exact ⟨j - 1, by omega, by omega, fun θ => by rw [hq, tilt_turns, tilt_half]⟩
def RW (b σ₀ C : ℝ) : Prop :=
  ∀ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : R2d) (φ ℓ h σ m ζ θ : ℝ) (o : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))
theorem exists_RW {b : ℝ} (h : RimWindowPrice b) : ∃ σ₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ RW b σ₀ C := by
  obtain ⟨σ₀, hσ, C, hC⟩ := h
  refine ⟨σ₀, hσ, max C 0, le_max_right _ _, fun A 𝒯 h1 h2 h3 z₀ φ ℓ h σ m ζ θ o hℓ hh h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_⟩
  refine le_trans ?_ (hC A 𝒯 h1 h2 h3 z₀ φ ℓ h σ m ζ θ o hℓ hh h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
  have : 0 ≤ 1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) this]
theorem RW.up {b σ₀ C : ℝ} (hR : RW b σ₀ C) {𝒯 : Finset (Finset R2d)} (hA : Erdos99Lean.IsBareHoop A) (h𝒯 : IsDelaunay A 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T)
    (z₀ : R2d) (φ ℓ d σ m ζ θ : ℝ) (o : R2d) (hℓ : 1 ≤ ℓ) (hd : 100 ≤ d) (hdℓ : d ≤ ℓ / 8) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ)
    (h1 : slab z₀ φ (ℓ / 2 + 10) (d / 8) (3 * d + 10) ⊆ hull A)
    (h2 : ∀ z ∈ hull A, |E99Hoop.pos z₀ φ z| ≤ ℓ / 2 + 10 → -(d / 8) ≤ lvl z₀ φ z)
    (h3 : Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (d / 2) (3 * d)) σ m)
    (h4 : ∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → p ∈ slab z₀ φ (ℓ / 2 + 10) (-(d / 8)) (d / 8) → ζ ≤ tiltDist β θ) :
    b * ℓ - C * (1 / ζ + σ * ℓ + m / d + d + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(d / 8)) (3 * d)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have e1 : d / ℓ * ℓ = d := div_mul_cancel₀ _ hℓ0.ne'
  have e2 : 3 * (d / ℓ) * ℓ = 3 * d := by rw [mul_assoc, e1]
  have key := hR A 𝒯 hA h𝒯 hadm z₀ (φ + π) ℓ (d / ℓ) σ m ζ θ o hℓ (by positivity) (by rw [div_le_iff₀ hℓ0]; linarith) (by rw [e1]; exact hd) hσ hσ₀ hm hζ
  rw [e1, e2] at key
  rw [← slab_flip z₀ φ _ (-(d / 8)) (3 * d), neg_neg]
  refine key ?_ ?_ ?_ ?_
  · rw [show -(3 * d) - 10 = -(3 * d + 10) by ring, slab_flip]
    exact h1
  · intro z hz hp
    change |E99Hoop.pos z₀ (φ + π) z| ≤ _ at hp
    change lvl z₀ (φ + π) z ≤ _
    rw [pos_flip, abs_neg] at hp
    rw [lvl_flip]
    linarith [h2 z hz hp]
  · rw [slab_flip]
    exact h3
  · intro p hp β hq _ hs
    refine h4 p hp β hq ?_
    rw [← slab_flip z₀ φ _ (-(d / 8)) (d / 8), neg_neg]
    exact hs
theorem pos_shift (z₀ : R2d) (φ x₀ : ℝ) (z : R2d) : E99Hoop.pos (pt z₀ φ x₀ 0) φ z = E99Hoop.pos z₀ φ z - x₀ := by
  have h : (inner ℝ (z - pt z₀ φ x₀ 0) (e φ) : ℝ) = inner ℝ (z - z₀) (e φ) - inner ℝ (pt z₀ φ x₀ 0 - z₀) (e φ) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact h.trans (congrArg _ (pos_pt z₀ φ x₀ 0))
theorem lvl_shift (z₀ : R2d) (φ x₀ : ℝ) (z : R2d) : lvl (pt z₀ φ x₀ 0) φ z = lvl z₀ φ z := by
  have h : (inner ℝ (z - pt z₀ φ x₀ 0) (e (φ + π / 2)) : ℝ) = inner ℝ (z - z₀) (e (φ + π / 2)) - inner ℝ (pt z₀ φ x₀ 0 - z₀) (e (φ + π / 2)) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact (h.trans (congrArg _ (lvl_pt z₀ φ x₀ 0))).trans (sub_zero _)
theorem mem_shift {z₀ : R2d} {φ x₀ l y₁ y₂ : ℝ} {z : R2d} : z ∈ slab (pt z₀ φ x₀ 0) φ l y₁ y₂ ↔ z ∈ win z₀ φ (x₀ - l) (x₀ + l) y₁ y₂ := by
  rw [mem_slab, pos_shift, lvl_shift, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
theorem window_pay {b σ₀ C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hR : RW b σ₀ C) {κ ι σ m ζ θ : ℝ} {o : R2d} (hF : Flat H κ a N) (hκ : 0 < κ) (hκι : κ ≤ ι / 64)
    (hι : ι ≤ 1 / 200) (hN : 800 ≤ ι * N) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ)
    (hfit : Fits (unitLattice θ o) A (H.band a N (ι / 32 * N) (2 * ι / 3 * N) ∩ H.ends a N) σ m) {u v : ℕ} (huv : u + v ≤ N)
    (hs : ∀ i, a + u ≤ i → i < a + u + v → ζ ≤ tiltDist (H.α i) θ) :
    b * (v - 2 * (κ * N + 11)) - b * (ι * N) - C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) ≤
      exIn H.tri (win (H.c a) (H.α a) (u + (κ * N + 11)) (u + v - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8))) := by
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
  have hκN : κ * N ≤ ι * N / 64 := by nlinarith
  have hκN0 : 0 ≤ κ * N := by positivity
  have hιN : ι * N ≤ N / 200 := by nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = v - 2 * (κ * N + 11) := ⟨_, rfl⟩
  have hE : 0 ≤ 1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1 := by positivity
  rw [← hℓ]
  rcases lt_or_ge ℓ (ι * N) with hlt | hge
  · refine le_trans ?_ (exIn_nonneg' H.adm _)
    linarith [mul_le_mul_of_nonneg_left hlt.le hb, mul_nonneg hC hE]
  have hdeep : ∀ z, u + κ * N + 1 ≤ E99Hoop.pos (H.c a) (H.α a) z → E99Hoop.pos (H.c a) (H.α a) z ≤ u + v - κ * N - 1 → ι * N / 64 ≤ lvl (H.c a) (H.α a) z →
      lvl (H.c a) (H.α a) z ≤ 3 * (ι * N / 8) + 10 →
      z ∈ H.band a N (lvl (H.c a) (H.α a) z - κ * N) (lvl (H.c a) (H.α a) z + κ * N) ∧ z ∈ H.ends a N := by
    intro z h1 h2 h3 h4
    have := hF.deep 0 N z (by omega) (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    simpa using this
  have hx1 : (u + v / 2 : ℝ) - (ℓ / 2 + 10) = u + κ * N + 1 := by rw [hℓ]; ring
  have hx2 : (u + v / 2 : ℝ) + (ℓ / 2 + 10) = u + v - κ * N - 1 := by rw [hℓ]; ring
  have key := hR.up (isBareHoop_iff.2 ⟨_, _, H.hoop⟩) H.del H.adm (pt (H.c a) (H.α a) (u + v / 2) 0) (H.α a) ℓ (ι * N / 8) σ m ζ θ o (by linarith) (by linarith) (by linarith)
    hσ hσ₀ hm hζ ?_ ?_ ?_ ?_
  · refine le_trans ?_ (key.trans ?_)
    · have h1 : ℓ ≤ N := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hσ
      have h3 : C * (1 / ζ + σ * ℓ + m / (ι * N / 8) + ι * N / 8 + 1) ≤ C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      linarith [mul_nonneg hb (by linarith : 0 ≤ ι * N)]
    · refine exIn_mono' H.del H.adm fun z _ hz => ?_
      have h1 := mem_shift.1 hz
      rw [show (u + v / 2 : ℝ) - ℓ / 2 = u + (κ * N + 11) by rw [hℓ]; ring, show (u + v / 2 : ℝ) + ℓ / 2 = u + v - (κ * N + 11) by rw [hℓ]; ring,
        show ι * N / 8 / 8 = ι * N / 64 by ring] at h1
      exact h1
  · intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    exact (hdeep z (by linarith) (by linarith) (by linarith) h4).1.1
  · intro z hz hp
    rw [pos_shift, abs_le] at hp
    rw [lvl_shift]
    have := hF.above z hz (by linarith [hp.1]) (by linarith [hp.2])
    linarith
  · refine hfit.mono (fun z hz => ?_) le_rfl le_rfl
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := hdeep z (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨⟨k1, k2, by linarith, by linarith⟩, k5⟩
  · intro p hp β hq hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    obtain ⟨i, i1, i2, i3⟩ := exists_side hF huv hp hq (by linarith) (by linarith) (by linarith) hκ.le
    rw [i3]
    exact hs i i1 i2
end Fl
end
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.Column
open scoped EuclideanGeometry Topology
open MeasureTheory Filter Set
namespace E99Hoop.ShortRun
noncomputable section
namespace Bk
structure Coords (i j : Fin 2) (P : ℝ × ℝ → R2d) : Prop where
  cont : Continuous P
  mp : MeasurePreserving P volume volume
  fst : ∀ p, P p i = p.1
  snd : ∀ p, P p j = p.2
  pt : ∀ z : R2d, P (z i, z j) = z
  ne : i ≠ j
theorem coords₀ : Coords 0 1 fun p => !₂[p.1, p.2] where
  cont := by fun_prop
  mp := mp_coords
  fst := fun _ => rfl
  snd := fun _ => rfl
  pt := fun _ => ext2 rfl rfl
  ne := by decide
theorem coords₁ : Coords 1 0 fun p => !₂[p.2, p.1] where
  cont := by fun_prop
  mp := mp_coords.comp Measure.measurePreserving_swap
  fst := fun _ => rfl
  snd := fun _ => rfl
  pt := fun _ => ext2 rfl rfl
  ne := by decide
def rct (i j : Fin 2) (t₁ t₂ y₁ y₂ : ℝ) : Set R2d := {z | z i ∈ Ioo t₁ t₂ ∧ z j ∈ Ioo y₁ y₂}
variable {i j : Fin 2} {P : ℝ × ℝ → R2d} {t₁ t₂ y₁ y₂ : ℝ} {α β : ℝ → ℝ}
theorem isOpen_rct : IsOpen (rct i j t₁ t₂ y₁ y₂) :=
  (isOpen_Ioo.preimage (show Continuous fun z : R2d => z i by fun_prop)).inter (isOpen_Ioo.preimage (show Continuous fun z : R2d => z j by fun_prop))
theorem isTest_mul (hP : Coords i j P) (a1 : ContDiff ℝ 1 α) (a2 : HasCompactSupport α) (a3 : tsupport α ⊆ Ioo t₁ t₂) (b1 : ContDiff ℝ 1 β) (b2 : HasCompactSupport β)
    (b3 : tsupport β ⊆ Ioo y₁ y₂) : Dens.IsTest (rct i j t₁ t₂ y₁ y₂) fun z : R2d => α (z i) * β (z j) := by
  have hK : IsCompact (P '' (tsupport α ×ˢ tsupport β)) := (a2.isCompact.prod b2.isCompact).image hP.cont
  have hsub : tsupport (fun z : R2d => α (z i) * β (z j)) ⊆ P '' (tsupport α ×ˢ tsupport β) := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    have h1 := mul_ne_zero_iff.1 hz
    exact ⟨(z i, z j), ⟨subset_tsupport _ h1.1, subset_tsupport _ h1.2⟩, hP.pt z⟩
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  · exact (a1.comp (contDiff_euclidean.1 contDiff_id i)).mul (b1.comp (contDiff_euclidean.1 contDiff_id j))
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP.fst]
      exact a3 hp.1
    · rw [hP.snd]
      exact b3 hp.2
theorem fderiv_mul (hP : Coords i j P) (a1 : ContDiff ℝ 1 α) (b1 : ContDiff ℝ 1 β) (z : R2d) :
    fderiv ℝ (fun z : R2d => α (z i) * β (z j)) z (EuclideanSpace.single j 1) = α (z i) * deriv β (z j) := by
  have hd : DifferentiableAt ℝ (fun z : R2d => α (z i) * β (z j)) z :=
    ((a1.comp (contDiff_euclidean.1 contDiff_id i)).mul (b1.comp (contDiff_euclidean.1 contDiff_id j))).differentiable one_ne_zero z
  have h1 : HasDerivAt (fun s : ℝ => z + s • (EuclideanSpace.single j 1 : R2d)) (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1 : R2d)).const_add z
  have h2 : HasDerivAt (fun s : ℝ => α ((z + s • (EuclideanSpace.single j 1 : R2d)) i) * β ((z + s • (EuclideanSpace.single j 1 : R2d)) j))
      (fderiv ℝ (fun z : R2d => α (z i) * β (z j)) z (EuclideanSpace.single j 1)) 0 := by
    have h3 : HasFDerivAt (fun z : R2d => α (z i) * β (z j)) (fderiv ℝ (fun z : R2d => α (z i) * β (z j)) z) (z + (0 : ℝ) • (EuclideanSpace.single j 1 : R2d)) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (fun s : ℝ => α ((z + s • (EuclideanSpace.single j 1 : R2d)) i) * β ((z + s • (EuclideanSpace.single j 1 : R2d)) j)) = fun s : ℝ => α (z i) * β (z j + s) := by
    funext s
    simp [hP.ne]
  rw [h4] at h2
  have h5 : HasDerivAt (fun s : ℝ => α (z i) * β (z j + s)) (α (z i) * deriv β (z j)) 0 := by
    have h6 : HasDerivAt β (deriv β (z j)) (z j + 0) := by
      rw [add_zero]
      exact (b1.differentiable one_ne_zero _).hasDerivAt
    exact (h6.comp_const_add (z j) 0).const_mul _
  exact h2.unique h5
theorem column_half (hP : Coords i j P) {b : ℝ} {μ : Measure R2d} {E : Set R2d} (hb : 0 < b) [IsFiniteMeasure μ] (hE : MeasurableSet E)
    (hflux : FluxLe b (rct i j t₁ t₂ y₁ y₂) μ E) {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo t₁ t₂)
    (h : ∀ᵐ t, t ∈ T → volume {y ∈ Ioo y₁ y₂ | P (t, y) ∈ E} ≠ 0 ∧ volume {y ∈ Ioo y₁ y₂ | P (t, y) ∉ E} ≠ 0) :
    b * volume.real T ≤ μ.real (rct i j t₁ t₂ y₁ y₂) := by
  have hG : MeasurableSet (rct i j t₁ t₂ y₁ y₂) := isOpen_rct.measurableSet
  have hci : Continuous fun z : R2d => z i := by fun_prop
  have hEm : MeasurableSet (P ⁻¹' E) := hP.mp.measurable hE
  have h0 : ((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : R2d => z i).real univ = μ.real (rct i j t₁ t₂ y₁ y₂) := by
    rw [measureReal_def, Measure.map_apply hci.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, measureReal_def]
  rw [← h0]
  refine column_core (E := P ⁻¹' E) hb hEm (fun α β a1 a2 a3 a4 a5 b1 b2 b3 b4 => ?_) hT hTs h
  have hf := isTest_mul hP a1 a2 a3 b1 b2 b3
  have h1 := hflux _ hf (fun z => mul_nonneg (a4 _) (b4 _).1) (EuclideanSpace.single j 1) (by simp)
  simp only [fderiv_mul hP a1 b1] at h1
  have h2 : ∫ z in E, α (z i) * deriv β (z j) = ∫ t, α t * ∫ y in {y | (t, y) ∈ P ⁻¹' E}, deriv β y := by
    have hi : Integrable (E.indicator fun z : R2d => α (z i) * deriv β (z j)) := by
      refine Integrable.indicator ?_ hE
      have h3 := hf.integrable_fderiv_apply (EuclideanSpace.single j 1)
      simpa only [fderiv_mul hP a1 b1] using h3
    have h3 : ∫ z, E.indicator (fun z : R2d => α (z i) * deriv β (z j)) z = ∫ p : ℝ × ℝ, E.indicator (fun z : R2d => α (z i) * deriv β (z j)) (P p) := by
      rw [← integral_map hP.mp.measurable.aemeasurable (by rw [hP.mp.map_eq]; exact hi.1), hP.mp.map_eq]
    have h4 : Integrable (fun p : ℝ × ℝ => E.indicator (fun z : R2d => α (z i) * deriv β (z j)) (P p)) (volume.prod volume) :=
      (hP.mp.integrable_comp hi.1).2 hi
    rw [← integral_indicator hE, h3, Measure.volume_eq_prod, integral_prod _ h4]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hs : MeasurableSet {y | (t, y) ∈ P ⁻¹' E} := measurable_prodMk_left hEm
    change ∫ y, E.indicator (fun z : R2d => α (z i) * deriv β (z j)) (P (t, y)) = α t * ∫ y in {y | (t, y) ∈ P ⁻¹' E}, deriv β y
    rw [← integral_const_mul, ← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change E.indicator (fun z : R2d => α (z i) * deriv β (z j)) (P (t, y)) = {y | (t, y) ∈ P ⁻¹' E}.indicator (fun y => α t * deriv β y) y
    by_cases hy : P (t, y) ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (t, y) ∈ P ⁻¹' E} from hy), hP.fst, hP.snd]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | (t, y) ∈ P ⁻¹' E} from hy)]
  have h3 : ∫ z, α (z i) * β (z j) ∂μ ≤ ∫ t, α t ∂((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : R2d => z i) := by
    have hα : Integrable α ((μ.restrict (rct i j t₁ t₂ y₁ y₂)).map fun z : R2d => z i) := a1.continuous.integrable_of_hasCompactSupport a2
    rw [integral_map hci.measurable.aemeasurable a1.continuous.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rct i j t₁ t₂ y₁ y₂) (fun z hz => hf.eq_zero hz)]
    exact integral_mono (hf.integrable μ).integrableOn ((integrable_map_measure a1.continuous.aestronglyMeasurable hci.measurable.aemeasurable).1 hα)
      fun z => mul_le_of_le_one_right (a4 _) (b4 _).2
  rw [← h2]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
theorem box_eq₀ (t₁ t₂ y₁ y₂ : ℝ) : box t₁ t₂ y₁ y₂ = rct 0 1 t₁ t₂ y₁ y₂ := rfl
theorem box_eq₁ (t₁ t₂ y₁ y₂ : ℝ) : box t₁ t₂ y₁ y₂ = rct 1 0 y₁ y₂ t₁ t₂ := Set.ext fun _ => and_comm
end Bk
theorem columnVar : ColumnVar := by
  intro b μ E t₁ t₂ y₁ y₂ hb _ hE _ _ hflux
  refine ⟨fun T hT hTs h => ?_, fun T hT hTs h => ?_⟩
  · rw [Bk.box_eq₀] at hflux ⊢
    exact Bk.column_half Bk.coords₀ hb hE hflux hT hTs h
  · rw [Bk.box_eq₁] at hflux ⊢
    exact Bk.column_half Bk.coords₁ hb hE hflux hT hTs h
end
end E99Hoop.ShortRun
end

section -- E99Hoop.ShortRun.StripFrame
open scoped EuclideanGeometry
open Real MeasureTheory Filter
namespace E99Hoop.ShortRun
open Rim Price Box.Mo
noncomputable section
namespace St
def cbox (t₁ t₂ y₁ y₂ : ℝ) : Set R2d := {z | (t₁ ≤ z 0 ∧ z 0 ≤ t₂) ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂}
def fr (z₀ : R2d) (φ : ℝ) : R2d ≃ᵃⁱ[ℝ] R2d := (shift (-z₀)).trans (Box.Mo.turn (-φ))
theorem fr_apply (z₀ : R2d) (φ : ℝ) (z : R2d) : fr z₀ φ z = rot (-φ) (-z₀ + z) := rfl
theorem fr_zero (z₀ : R2d) (φ : ℝ) (z : R2d) : fr z₀ φ z 0 = pos z₀ φ z := by
  rw [fr_apply, pos_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, J_zero_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring
theorem fr_one (z₀ : R2d) (φ : ℝ) (z : R2d) : fr z₀ φ z 1 = lvl z₀ φ z := by
  rw [fr_apply, lvl_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring
theorem fr_win (z₀ : R2d) (φ t₁ t₂ y₁ y₂ : ℝ) : fr z₀ φ '' win z₀ φ t₁ t₂ y₁ y₂ = cbox t₁ t₂ y₁ y₂ :=
  image_eq_of fun z => by
    unfold cbox win
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, fr_zero, fr_one]
theorem fr_lattice (z₀ : R2d) (φ θ : ℝ) (o : R2d) : fr z₀ φ '' unitLattice θ o = unitLattice (θ - φ) (rot (-φ) (-z₀ + o)) := by
  have h1 : fr z₀ φ '' unitLattice θ o = Box.Mo.turn (-φ) '' (shift (-z₀) '' unitLattice θ o) := by
    rw [Set.image_image]
    rfl
  rw [h1, shift_lattice, turn_lattice, sub_eq_add_neg]
theorem fr_fits {z₀ : R2d} {φ θ t₁ t₂ y₁ y₂ σ m : ℝ} {o : R2d} {Y : Finset R2d} (h : Fits (unitLattice θ o) Y (win z₀ φ t₁ t₂ y₁ y₂) σ m) :
    Fits (unitLattice (θ - φ) (rot (-φ) (-z₀ + o))) (mv (fr z₀ φ) Y : Finset R2d) (cbox t₁ t₂ y₁ y₂) σ m := by
  rw [← fr_lattice, ← fr_win z₀]
  exact fits_mv h
theorem fr_exIn {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (z₀ : R2d) (φ t₁ t₂ y₁ y₂ : ℝ) :
    exIn (mvT (fr z₀ φ) 𝒯) (cbox t₁ t₂ y₁ y₂) = exIn 𝒯 (win z₀ φ t₁ t₂ y₁ y₂) := by
  rw [← fr_win z₀ φ, exIn_mv h]
theorem fr_admissible {𝒯 : Finset (Finset R2d)} (z₀ : R2d) (φ : ℝ) (h : ∀ T ∈ 𝒯, AdmissibleF T) : ∀ T ∈ mvT (fr z₀ φ) 𝒯, AdmissibleF T := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
  exact admissibleF_mv (h S hS)
theorem fr_hull {Y : Finset R2d} {z₀ : R2d} {φ t₁ t₂ y₁ y₂ : ℝ} (h : win z₀ φ t₁ t₂ y₁ y₂ ⊆ hull Y) : cbox t₁ t₂ y₁ y₂ ⊆ hull (mv (fr z₀ φ) Y) := by
  rw [hull_mv, ← fr_win z₀ φ]
  exact Set.image_mono h
theorem scaled_box_subset {S : ℝ} (hS : 0 < S) (t₁ t₂ y₁ y₂ : ℝ) : scaled S (box t₁ t₂ y₁ y₂) ⊆ cbox (t₁ * S) (t₂ * S) (y₁ * S) (y₂ * S) := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  rw [inv_mul_eq_div] at h1 h2 h3 h4
  exact ⟨⟨((lt_div_iff₀ hS).1 h1).le, ((div_lt_iff₀ hS).1 h2).le⟩, ((lt_div_iff₀ hS).1 h3).le, ((div_lt_iff₀ hS).1 h4).le⟩
theorem isOpen_box (t₁ t₂ y₁ y₂ : ℝ) : IsOpen (box t₁ t₂ y₁ y₂) := by
  have c : ∀ i : Fin 2, Continuous fun w : R2d => w i := fun i => by fun_prop
  exact ((isOpen_lt continuous_const (c 0)).inter (isOpen_lt (c 0) continuous_const)).inter
    ((isOpen_lt continuous_const (c 1)).inter (isOpen_lt (c 1) continuous_const))
theorem isBounded_box (t₁ t₂ y₁ y₂ : ℝ) : Bornology.IsBounded (box t₁ t₂ y₁ y₂) := by
  refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := (|t₁| + |t₂|) + (|y₁| + |y₂|))).subset ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have a0 : |p 0| ≤ |t₁| + |t₂| := abs_le.2 ⟨by linarith [neg_abs_le t₁, abs_nonneg t₂], by linarith [le_abs_self t₂, abs_nonneg t₁]⟩
  have a1 : |p 1| ≤ |y₁| + |y₂| := abs_le.2 ⟨by linarith [neg_abs_le y₁, abs_nonneg y₂], by linarith [le_abs_self y₂, abs_nonneg y₁]⟩
  refine le_trans ?_ (add_le_add a0 a1)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
theorem box_subset {t₁ t₂ y₁ y₂ t₁' t₂' y₁' y₂' : ℝ} (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') (h3 : y₁' ≤ y₁) (h4 : y₂ ≤ y₂') : box t₁ t₂ y₁ y₂ ⊆ box t₁' t₂' y₁' y₂' :=
  fun _ h => ⟨⟨h1.trans_lt h.1.1, h.1.2.trans_le h2⟩, h3.trans_lt h.2.1, h.2.2.trans_le h4⟩
end St
end
end E99Hoop.ShortRun
end

section -- E99Hoop.Block.CalibRim
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block.Ca
noncomputable section
variable (S : Runs) {ι : ℝ}
theorem G'_eq (ι : ℝ) : S.G' ι = rect S.φ 0 S.lam (-(3 * ι * S.lam)) 1 := by
  ext z
  simp only [Runs.G', rect, Set.mem_ofPred_eq, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
theorem mem_half (z : R2d) : z ∈ Dens.halfPlane 0 S.ν ↔ lvl 0 S.φ z < 0 := Iff.rfl
theorem G_eq (ι : ℝ) : S.G ι = rect S.φ 0 S.lam (-(3 * ι * S.lam)) 0 := by
  ext z
  rw [Runs.G, Set.mem_inter_iff, mem_half, G'_eq]
  simp only [rect, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h2, h3, h1⟩
    exact ⟨h1, h2, h3, by linarith⟩
theorem isOpen_G' (ι : ℝ) : IsOpen (S.G' ι) := by
  rw [G'_eq]
  exact isOpen_rect _ _ _ _ _
theorem bounded_G' (ι : ℝ) : Bornology.IsBounded (S.G' ι) := by
  refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := S.lam + (|3 * ι * S.lam| + 1))).subset fun z hz => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 := Price.dist_le_pos_lvl 0 S.φ z 0
  have h6 : pos 0 S.φ 0 = 0 := by rw [pos, sub_zero, inner_zero_left]
  have h7 : lvl 0 S.φ 0 = 0 := by rw [lvl, sub_zero, inner_zero_left]
  rw [h6, h7, sub_zero, sub_zero, abs_of_pos h1] at h5
  have h8 : |lvl 0 S.φ z| ≤ |3 * ι * S.lam| + 1 := by
    rw [abs_le]
    have := le_abs_self (3 * ι * S.lam)
    have := abs_nonneg (3 * ι * S.lam)
    constructor <;> linarith
  rw [Metric.mem_closedBall]
  linarith
theorem isRim (ι : ℝ) : Dens.IsRim (S.G ι) (S.G' ι) (S.σ ι) (fun _ => S.ν) 1 :=
  Dens.isRim_half (isFrame_e S.φ) 0 (isOpen_G' S ι) (bounded_G' S ι)
theorem sigma_finite (ι : ℝ) : IsFiniteMeasure (S.σ ι) :=
  Dens.lineMeasure_finite (norm_e _) (isOpen_G' S ι) (bounded_G' S ι) 0
theorem pos_line (t : ℝ) : pos 0 S.φ ((0 : R2d) + t • e S.φ) = t := by
  rw [pos, sub_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
  ring
theorem lvl_line (t : ℝ) : lvl 0 S.φ ((0 : R2d) + t • e S.φ) = 0 := by
  rw [lvl, sub_zero, zero_add, real_inner_smul_left, (isFrame_e S.φ).orth, mul_zero]
theorem eq_line {x : R2d} (hx : lvl 0 S.φ x = 0) : x = (0 : R2d) + pos 0 S.φ x • e S.φ := by
  have h := (isFrame_e S.φ).expand x
  rw [real_inner_comm x (e S.φ), real_inner_comm x (e (S.φ + π / 2))] at h
  rw [lvl, sub_zero] at hx
  rw [hx, zero_smul, add_zero] at h
  rw [zero_add, pos, sub_zero]
  exact h
theorem sigma_univ (hι : 0 < ι) : (S.σ ι).real Set.univ = S.lam := by
  have hl := S.lam_pos
  have h : {t : ℝ | (0 : R2d) + t • e S.φ ∈ Set.univ ∩ S.G' ι} = Set.Ioo 0 S.lam := by
    ext t
    simp only [Set.univ_inter, Runs.G', Set.mem_ofPred_eq, pos_line, lvl_line, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by have : 0 < 3 * ι * S.lam := by positivity
                        linarith, one_pos⟩
  rw [measureReal_def, Runs.σ, Dens.lineMeasure_apply MeasurableSet.univ (isOpen_G' S ι).measurableSet, h, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hl.le]
theorem ae_rim (ι : ℝ) : ∀ᵐ x ∂(S.σ ι), x ∈ S.G' ι ∧ lvl 0 S.φ x = 0 := by
  have hm : MeasurableSet {x : R2d | x ∈ S.G' ι ∧ lvl 0 S.φ x = 0} :=
    (isOpen_G' S ι).measurableSet.inter (isClosed_eq (continuous_lvl _) continuous_const).measurableSet
  rw [ae_iff, show {x : R2d | ¬(x ∈ S.G' ι ∧ lvl 0 S.φ x = 0)} = {x : R2d | x ∈ S.G' ι ∧ lvl 0 S.φ x = 0}ᶜ from rfl, Runs.σ,
    Dens.lineMeasure_apply hm.compl (isOpen_G' S ι).measurableSet]
  convert measure_empty (μ := (volume : Measure ℝ))
  exact ⟨fun ⟨ht1, ht2⟩ => ht1 ⟨ht2, lvl_line S _⟩, False.elim⟩
theorem sigma_ball {x : R2d} (hx : x ∈ S.G' ι) (h0 : lvl 0 S.φ x = 0) : ∀ᶠ r : ℝ in 𝓝[>] 0, (S.σ ι).real (Metric.closedBall x r) = 2 * r := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (isOpen_G' S ι) x hx
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have h1 : Metric.closedBall x r ⊆ S.G' ι := (Metric.closedBall_subset_ball hr.2).trans hb
  have h2 : {t : ℝ | (0 : R2d) + t • e S.φ ∈ Metric.closedBall x r ∩ S.G' ι} = Metric.closedBall (pos 0 S.φ x) r := by
    rw [Set.inter_eq_left.2 h1]
    ext t
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, Metric.mem_closedBall]
    conv_lhs => rw [eq_line S h0]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, norm_e, mul_one, Real.dist_eq, Real.norm_eq_abs]
  rw [measureReal_def, Runs.σ, Dens.lineMeasure_apply Metric.isClosed_closedBall.measurableSet (isOpen_G' S ι).measurableSet, h2,
    ← measureReal_def, Real.volume_real_closedBall hr.1.le]
theorem tendsto_density (ι : ℝ) (μ : Measure R2d) [IsFiniteMeasure μ] : ∀ᵐ x ∂(S.σ ι),
    Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv (S.σ ι) x).toReal) := by
  have := sigma_finite S ι
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ (S.σ ι), Measure.rnDeriv_lt_top μ (S.σ ι), ae_rim S ι] with x h1 h2 h3
  refine ((ENNReal.tendsto_toReal h2.ne).comp h1).congr' ?_
  filter_upwards [sigma_ball S h3.1 h3.2] with r hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hr]
theorem inner_zero (ι : ℝ) (μ : Measure R2d) [IsFiniteMeasure μ] : ∀ᵐ x ∂(S.σ ι),
    Tendsto (fun r : ℝ => (μ.restrict (S.G ι)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  have := sigma_finite S ι
  have hG := (isRim S ι).isOpen.measurableSet
  have hsing : (μ.restrict (S.G ι)).MutuallySingular (S.σ ι) := by
    refine ⟨(S.G ι)ᶜ, hG.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply hG.compl, Set.compl_inter_self, measure_empty]
    · rw [compl_compl, measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_rim S ι] with x hx h
      have h1 : lvl 0 S.φ x < 0 := (mem_half S x).1 h.1
      exact h1.ne hx.2
  filter_upwards [tendsto_density S ι (μ.restrict (S.G ι)), hsing.rnDeriv_ae_eq_zero] with x h1 h2
  rwa [h2, Pi.zero_apply, ENNReal.toReal_zero] at h1
theorem integrable_density (ι : ℝ) (μ : Measure R2d) [IsFiniteMeasure μ] : Integrable (fun x => (μ.rnDeriv (S.σ ι) x).toReal) (S.σ ι) :=
  have := sigma_finite S ι
  Measure.integrable_toReal_rnDeriv
theorem density_mass (ι : ℝ) (μ : Measure R2d) [IsFiniteMeasure μ] :
    ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + μ.real (S.G ι) ≤ μ.real Set.univ := by
  have := sigma_finite S ι
  have hG := (isRim S ι).isOpen.measurableSet
  have h0 : S.σ ι (S.G ι) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_rim S ι] with x hx h
    have h1 : lvl 0 S.φ x < 0 := (mem_half S x).1 h.1
    exact h1.ne hx.2
  have h1 : (S.σ ι).restrict (S.G ι)ᶜ = S.σ ι := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  have h2 := Measure.setIntegral_toReal_rnDeriv_le (μ := μ) (ν := S.σ ι) (s := (S.G ι)ᶜ) (measure_ne_top _ _)
  rw [h1] at h2
  have h3 := measureReal_add_measureReal_compl (μ := μ) hG
  linarith
end
end E99Hoop.Block.Ca
end

section -- E99Hoop.Block.GeoHull
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ge
theorem inner_frame (φ : ℝ) (v w : R2d) :
    (inner ℝ v w : ℝ) = inner ℝ v (e φ) * inner ℝ (e φ) w + inner ℝ v (e (φ + π / 2)) * inner ℝ (e (φ + π / 2)) w := by
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(v 0 * w 0) - v 1 * w 1) * Real.sin_sq_add_cos_sq φ
theorem abs_inner_e_le (v : R2d) (b : ℝ) : |(inner ℝ v (e b) : ℝ)| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm v (e b)
  rwa [norm_e, mul_one] at h
theorem inner_near {v : R2d} {a κ : ℝ} (h : ‖v - e a‖ ≤ κ) (b : ℝ) : |(inner ℝ (e b) v : ℝ) - Real.cos (b - a)| ≤ κ := by
  have h1 : (inner ℝ (e b) v : ℝ) - Real.cos (b - a) = inner ℝ (v - e a) (e b) := by
    rw [inner_sub_left, inner_e_e, real_inner_comm, ← Real.cos_neg (a - b), neg_sub]
  rw [h1]
  exact (abs_inner_e_le _ _).trans h
theorem pos_sub (z₀ : R2d) (φ : ℝ) (z w : R2d) : pos z₀ φ z - pos z₀ φ w = inner ℝ (z - w) (e φ) := by
  rw [pos, pos, ← inner_sub_left]
  congr 1
  abel
theorem lvl_sub (z₀ : R2d) (φ : ℝ) (z w : R2d) : lvl z₀ φ z - lvl z₀ φ w = inner ℝ (z - w) (e (φ + π / 2)) := by
  rw [lvl, lvl, ← inner_sub_left]
  congr 1
  abel
theorem coords {z₀ z : R2d} {φ t r : ℝ} (h : ‖z - z₀ - t • e φ‖ ≤ r) : |pos z₀ φ z - t| ≤ r ∧ |lvl z₀ φ z| ≤ r := by
  constructor
  · have h1 : pos z₀ φ z - t = inner ℝ (z - z₀ - t • e φ) (e φ) := by
      rw [inner_sub_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one, pos]
    rw [h1]
    exact (abs_inner_e_le _ _).trans h
  · have h1 : lvl z₀ φ z = inner ℝ (z - z₀ - t • e φ) (e (φ + π / 2)) := by
      rw [inner_sub_left, real_inner_smul_left, inner_e_e, show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero, sub_zero, lvl]
    rw [h1]
    exact (abs_inner_e_le _ _).trans h
theorem chain {f : ℤ → R2d} {u : R2d} {κ : ℝ} {p : ℤ} (m : ℕ) (h : ∀ j, p ≤ j → j < p + m → ‖f (j + 1) - f j - u‖ ≤ κ) :
    ‖f (p + m) - f p - (m : ℝ) • u‖ ≤ κ * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun j h2 h3 => h j h2 (by push_cast; omega)
    have h2 := h (p + m) (by omega) (by push_cast; omega)
    have h3 : f (p + (m + 1 : ℕ)) - f p - ((m + 1 : ℕ) : ℝ) • u = (f (p + m) - f p - (m : ℝ) • u) + (f (p + m + 1) - f (p + m) - u) := by
      rw [show (p + (m + 1 : ℕ) : ℤ) = p + m + 1 by push_cast; ring]
      push_cast
      module
    rw [h3]
    push_cast
    linarith [norm_add_le (f (p + m) - f p - (m : ℝ) • u) (f (p + m + 1) - f (p + m) - u)]
theorem chain_abs {f : ℤ → R2d} {u : R2d} {κ : ℝ} {p q : ℤ} (h : ∀ j, (p ≤ j ∧ j < q) ∨ (q ≤ j ∧ j < p) → ‖f (j + 1) - f j - u‖ ≤ κ) :
    ‖f q - f p - ((q : ℝ) - p) • u‖ ≤ κ * |(q : ℝ) - p| := by
  rcases le_total p q with hpq | hpq
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = p + m := ⟨(q - p).toNat, by omega⟩
    have h1 := chain m fun j h2 h3 => h j (Or.inl ⟨h2, h3⟩)
    have h2 : ((p + m : ℤ) : ℝ) - p = m := by push_cast; ring
    rw [h2, abs_of_nonneg (Nat.cast_nonneg m)]
    exact h1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = q + m := ⟨(p - q).toNat, by omega⟩
    have h1 := chain m fun j h2 h3 => h j (Or.inr ⟨h2, h3⟩)
    have h2 : (q : ℝ) - ((q + m : ℤ) : ℝ) = -m := by push_cast; ring
    have h3 : f q - f (q + m) - (-(m : ℝ)) • u = -(f (q + m) - f q - (m : ℝ) • u) := by module
    rw [h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg m), h3, norm_neg]
    exact h1
variable (S : Runs)
theorem R_top : Tendsto S.R atTop atTop := Real.tendsto_sqrt_atTop.comp S.top
theorem ev_R (B : ℝ) : ∀ᶠ n in atTop, B ≤ S.R n := (R_top S).eventually_ge_atTop B
theorem R_ge (n : ℕ) : 20 ≤ S.R n := (sqrt_facts (S.H n).big).1
theorem R_pos (n : ℕ) : 0 < S.R n := by linarith [R_ge S n]
theorem R_sq (n : ℕ) : S.R n ^ 2 = (S.H n).D := (sqrt_facts (S.H n).big).2
theorem ev_N {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n in atTop, |(S.N n : ℝ) - S.lam * S.R n| ≤ κ * S.R n := by
  filter_upwards [(Metric.tendsto_nhds.1 S.len) κ hκ] with n hn
  have hR := R_pos S n
  rw [Real.dist_eq] at hn
  change |(S.N n : ℝ) / S.R n - S.lam| < κ at hn
  have h1 : (S.N n : ℝ) - S.lam * S.R n = ((S.N n : ℝ) / S.R n - S.lam) * S.R n := by field_simp
  rw [h1, abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right hn.le hR.le
theorem angle_le {A : Finset R2d} (H : Rim.RimData A) {i j : ℤ} {X : ℝ} (h : |(j : ℝ) - i| ≤ X) :
    |H.α j - H.α i| ≤ 4 * X / H.D + 2 * (33 / 10 / √√H.D) := by
  have key : ∀ (i : ℤ) (m : ℕ), (m : ℝ) ≤ X → |H.α (i + m) - H.α i| ≤ 4 * X / H.D + 2 * (33 / 10 / √√H.D) := by
    intro i m hm
    have h1 := H.turn_le i m
    have h2 : 0 ≤ H.α (i + m) - H.α i := sub_nonneg.2 (H.α_mono.monotone (by omega))
    have hD : 0 < H.D := by linarith [H.D_ge]
    have h3 : 9 / √H.D ≤ 1 := by
      have := (sqrt_facts H.big).1
      change 20 ≤ √H.D at this
      rw [div_le_one (by linarith)]
      linarith
    have h4 : 2 * (m : ℝ) / H.D * (1 + 9 / √H.D) ≤ 2 * X / H.D * 2 := by
      apply mul_le_mul _ (by linarith) (by positivity) (by have := (Nat.cast_nonneg m).trans hm; positivity)
      gcongr
    have h5 : 2 * X / H.D * 2 = 4 * X / H.D := by ring
    rw [abs_of_nonneg h2]
    linarith
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = i + m := ⟨(j - i).toNat, by omega⟩
    refine key i m ?_
    push_cast at h
    rwa [add_sub_cancel_left, Nat.abs_cast] at h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = j + m := ⟨(i - j).toNat, by omega⟩
    rw [abs_sub_comm]
    refine key j m ?_
    push_cast at h
    rwa [abs_sub_comm, add_sub_cancel_left, Nat.abs_cast] at h
theorem norm_e_half (x φ : ℝ) : ‖e (x - π / 2) - e (φ + π / 2)‖ = ‖e x + e φ‖ := by
  have h : e (x - π / 2) - e (φ + π / 2) = -J (e x + e φ) := by
    rw [J_add, J_e φ, ← neg_J_e]
    abel
  rw [h, norm_neg, norm_J]
theorem near_dir {M κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n in atTop, ∀ j : ℤ, |(j : ℝ) - S.i n| ≤ M * S.R n →
    ‖e ((S.H n).α j) + e S.φ‖ ≤ κ ∧ ‖e ((S.H n).φ j) - e (S.φ + π / 2)‖ ≤ κ := by
  have h3 : Tendsto (fun n => √(S.R n)) atTop atTop := Real.tendsto_sqrt_atTop.comp (R_top S)
  filter_upwards [ev_R S (16 * M / κ), h3.eventually_ge_atTop (27 / κ), (Metric.tendsto_nhds.1 S.dir) (κ / 4) (by positivity)] with n h1 h2 h4 j hj
  have hR := R_pos S n
  have h5 := angle_le (S.H n) hj
  rw [← R_sq S n] at h5
  have h6 : √√(S.R n ^ 2) = √(S.R n) := by rw [Real.sqrt_sq hR.le]
  rw [h6] at h5
  have hr : 0 < √(S.R n) := Real.sqrt_pos.2 hR
  have h7 : 4 * (M * S.R n) / S.R n ^ 2 ≤ κ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ] at h1
    nlinarith
  have h8 : 33 / 10 / √(S.R n) ≤ κ / 8 := by
    rw [div_le_iff₀ hr]
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h9 : ‖e ((S.H n).α j) + e S.φ‖ ≤ 3 * κ / 4 := by
    rw [dist_eq_norm] at h4
    have k1 : e ((S.H n).α j) + e S.φ = -(e ((S.H n).α j + π) - e ((S.H n).α (S.i n) + π)) - (e ((S.H n).α (S.i n) + π) - e S.φ) := by
      rw [e_add_pi ((S.H n).α j)]
      abel
    have k2 := dist_e_le ((S.H n).α j + π) ((S.H n).α (S.i n) + π)
    rw [add_sub_add_right_eq_sub] at k2
    rw [k1]
    have k3 := norm_sub_le (-(e ((S.H n).α j + π) - e ((S.H n).α (S.i n) + π))) (e ((S.H n).α (S.i n) + π) - e S.φ)
    rw [norm_neg] at k3
    linarith
  refine ⟨by linarith, ?_⟩
  have k4 := (S.H n).polar.near j
  change |_ - _| ≤ 33 / 10 / √(S.R n) at k4
  have k5 := (dist_e_le ((S.H n).φ j) ((S.H n).α j - π / 2)).trans k4
  have k6 := norm_sub_le_norm_sub_add_norm_sub (e ((S.H n).φ j)) (e ((S.H n).α j - π / 2)) (e (S.φ + π / 2))
  rw [norm_e_half] at k6
  linarith
theorem near {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) : ∀ᶠ n in atTop, ∀ j : ℤ, |(j : ℝ) - (S.a n + S.N n)| ≤ M * S.R n →
    ‖e ((S.H n).α j) + e S.φ‖ ≤ κ ∧ ‖e ((S.H n).φ j) - e (S.φ + π / 2)‖ ≤ κ ∧
    ‖(S.H n).c j - S.o n - ((S.a n + S.N n : ℝ) - j) • e S.φ‖ ≤ κ * S.R n := by
  have hκ' : 0 < min κ (κ / M) := lt_min hκ (by positivity)
  filter_upwards [near_dir S (M := M + S.lam + 1) hκ', ev_N S one_pos] with n h1 h2 j hj
  have hR := R_pos S n
  have hlo : (S.a n : ℝ) ≤ S.i n := by exact_mod_cast S.lo n
  have hhi : (S.i n : ℝ) < S.a n + S.N n := by exact_mod_cast S.hi n
  have h3 := (abs_le.1 h2).2
  have key : ∀ l : ℤ, |(l : ℝ) - (S.a n + S.N n)| ≤ M * S.R n → |(l : ℝ) - S.i n| ≤ (M + S.lam + 1) * S.R n := by
    intro l hl
    have h4 := abs_le.1 hl
    rw [abs_le]
    constructor <;> nlinarith [h4.1, h4.2]
  have h5 := h1 j (key j hj)
  refine ⟨h5.1.trans (min_le_left _ _), h5.2.trans (min_le_left _ _), ?_⟩
  have h6 := chain_abs (f := (S.H n).c) (u := -e S.φ) (κ := κ / M) (p := S.a n + S.N n) (q := j) fun l hl => by
    have h7 := abs_le.1 hj
    have h8 : |(l : ℝ) - (S.a n + S.N n)| ≤ M * S.R n := by
      rcases hl with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · have v1 : ((S.a n + S.N n : ℤ) : ℝ) ≤ l := by exact_mod_cast u1
        have v2 : (l : ℝ) < j := by exact_mod_cast u2
        push_cast at v1
        rw [abs_le]
        constructor <;> nlinarith [h7.2]
      · have v1 : (j : ℝ) ≤ l := by exact_mod_cast u1
        have v2 : (l : ℝ) < ((S.a n + S.N n : ℤ) : ℝ) := by exact_mod_cast u2
        push_cast at v2
        rw [abs_le]
        constructor <;> nlinarith [h7.1]
    rw [(S.H n).c_step, sub_neg_eq_add]
    exact (h1 l (key l h8)).1.trans (min_le_right _ _)
  have h9 : (S.H n).c j - S.o n - ((S.a n + S.N n : ℝ) - j) • e S.φ = (S.H n).c j - (S.H n).c (S.a n + S.N n) - ((j : ℝ) - ((S.a n + S.N n : ℤ) : ℝ)) • -e S.φ := by
    rw [Runs.o]
    push_cast
    module
  rw [h9]
  refine h6.trans ?_
  push_cast
  calc κ / M * |(j : ℝ) - (S.a n + S.N n)| ≤ κ / M * (M * S.R n) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = κ * S.R n := by field_simp
theorem hull_under {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), |pos (S.o n) S.φ z| ≤ M * S.R n → lvl (S.o n) S.φ z ≤ ε * S.R n := by
  have hlam := S.lam_pos
  set B := M + S.lam + 2 with hB
  have hB0 : 0 < B := by positivity
  set κ := min (1 / 2) (ε / (1 + 2 * B)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ * (1 + 2 * B) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [near S (M := S.lam + 1) (by positivity) hκ0, ev_N S one_pos] with n h1 h2 z hz hp
  have hR := R_pos S n
  have hlo : (S.a n : ℝ) ≤ S.i n := by exact_mod_cast S.lo n
  have hhi : (S.i n : ℝ) < S.a n + S.N n := by exact_mod_cast S.hi n
  have h3 := (abs_le.1 h2).2
  obtain ⟨d1, -, d3⟩ := h1 (S.i n) (by rw [abs_le]; constructor <;> nlinarith)
  obtain ⟨c1, c2⟩ := coords d3
  have c3 := abs_le.1 c1
  have c4 := abs_le.1 c2
  have h4 := (S.H n).side_normal (S.i n) (left_mem_segment ℝ _ _) hz
  rw [← norm_e_half] at d1
  rw [inner_frame S.φ, ← pos_sub (S.o n), ← lvl_sub (S.o n)] at h4
  have h5 := abs_le.1 (inner_near d1 S.φ)
  have h6 := abs_le.1 (inner_near d1 (S.φ + π / 2))
  rw [show S.φ - (S.φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, sub_zero] at h5
  rw [sub_self, Real.cos_zero] at h6
  set x := (inner ℝ (e S.φ) (e ((S.H n).α (S.i n) - π / 2)) : ℝ)
  set y := (inner ℝ (e (S.φ + π / 2)) (e ((S.H n).α (S.i n) - π / 2)) : ℝ)
  set P := pos (S.o n) S.φ z - pos (S.o n) S.φ ((S.H n).c (S.i n)) with hP
  set Q := lvl (S.o n) S.φ z - lvl (S.o n) S.φ ((S.H n).c (S.i n)) with hQ
  have hp' := abs_le.1 hp
  have hκR : κ * S.R n ≤ 1 / 2 * S.R n := mul_le_mul_of_nonneg_right hκ1 hR.le
  have h7 : |P| ≤ B * S.R n := by
    rw [abs_le, hP, hB]
    constructor <;> nlinarith [c3.1, c3.2, hp'.1, hp'.2]
  have h8 : -(κ * (B * S.R n)) ≤ P * x := by
    have k1 : |P * x| ≤ B * S.R n * κ := by
      rw [abs_mul]
      exact mul_le_mul h7 (abs_le.2 h5) (abs_nonneg _) (by positivity)
    linarith [(abs_le.1 k1).1]
  have h9 : Q ≤ 2 * κ * (B * S.R n) := by
    by_contra hc
    rw [not_le] at hc
    have hQ0 : 0 < Q := lt_of_le_of_lt (by positivity) hc
    have k2 : Q * (1 / 2) ≤ Q * y := mul_le_mul_of_nonneg_left (by linarith [h6.1]) hQ0.le
    linarith
  have h10 := mul_le_mul_of_nonneg_right hκ2 hR.le
  linarith [c4.2]
theorem under_core {K : Set R2d} (hK : Convex ℝ K) {z₀ O p q z : R2d} {φ M ε κ R m : ℝ} (hM : 0 < M) (hR : 0 < R) (hκ0 : 0 < κ) (hκ2 : κ ≤ ε) (hκ3 : κ ≤ M / 4)
    (h3 : 88 * M ≤ R) (m1 : 3 * (M * R) ≤ m) (hO : O ∈ K) (hpK : p ∈ K) (hqK : q ∈ K) (p4 : |pos z₀ φ p - -m| ≤ κ * R) (p5 : |lvl z₀ φ p| ≤ κ * R)
    (q4 : |pos z₀ φ q - m| ≤ κ * R) (q5 : |lvl z₀ φ q| ≤ κ * R) (hOp : |pos z₀ φ O| ≤ 1 / 8 * R ^ 2) (hOl : lvl z₀ φ O ≤ -(1 / 4 * R ^ 2))
    (hp : |pos z₀ φ z| ≤ M * R) (hl1 : -(M * R) ≤ lvl z₀ φ z) (hl2 : lvl z₀ φ z ≤ -(ε * R)) : z ∈ K := by
  have p6 := abs_le.1 p4
  have q6 := abs_le.1 q4
  have p7 := abs_le.1 p5
  have q7 := abs_le.1 q5
  have hp' := abs_le.1 hp
  have hMR : 0 < M * R := by positivity
  have hκR : κ * R ≤ 1 / 4 * (M * R) := by
    have := mul_le_mul_of_nonneg_right hκ3 hR.le
    linarith
  have hκR0 : 0 < κ * R := by positivity
  have hκR' : κ * R ≤ ε * R := mul_le_mul_of_nonneg_right hκ2 hR.le
  obtain ⟨s, s0, s1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ) (x := pos z₀ φ z) hK hpK hqK (by linarith [p6.2, hp'.1]) (by linarith [q6.1, hp'.2])
  have t0 : 0 ≤ 8 * M / R := by positivity
  have t1 : 8 * M / R ≤ 1 / 11 := by
    rw [div_le_iff₀ hR]
    linarith
  have t2 : 8 * M / R * (R ^ 2) = 8 * (M * R) := by field_simp
  set t := 8 * M / R
  have t3 : |t * pos z₀ φ O| ≤ M * R := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul_of_nonneg_left hOp t0
    linarith
  have t4 := abs_le.1 t3
  have t5 : t * lvl z₀ φ O ≤ -(2 * (M * R)) := by
    have := mul_le_mul_of_nonneg_left hOl t0
    linarith
  have ht : 0 ≤ 1 - t := by linarith
  have up : ∀ x : ℝ, |x| ≤ κ * R → (1 - t) * x ≤ κ * R := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 ht
    have h2 := mul_nonneg t0 hκR0.le
    linarith
  refine Rim.mem_of_under (z₀ := z₀) (φ := φ) (t := t) hK hO hpK hqK hs t0 (by linarith) hsx ?_ ?_ ?_ ?_ ?_
  · rw [Rim.lvl_comb]
    have k1 := mul_le_mul_of_nonneg_left p7.1 (by linarith : 0 ≤ 1 - s)
    have k2 := mul_le_mul_of_nonneg_left q7.1 s0
    linarith
  · have k1 : pos z₀ φ p ≤ -(11 / 4 * (M * R)) := by linarith [p6.2]
    have k2 := mul_le_mul_of_nonneg_left k1 ht
    have k3 := mul_le_mul_of_nonneg_right t1 hMR.le
    linarith [t4.2, hp'.1]
  · linarith [up _ p5]
  · have k1 : 11 / 4 * (M * R) ≤ pos z₀ φ q := by linarith [q6.1]
    have k2 := mul_le_mul_of_nonneg_left k1 ht
    have k3 := mul_le_mul_of_nonneg_right t1 hMR.le
    linarith [t4.1, hp'.2]
  · linarith [up _ q5]
theorem centre_low {n : ℕ} {κ : ℝ} (hκ : κ ≤ 1 / 8) (b2 : ‖e ((S.H n).φ (S.a n + S.N n)) - e (S.φ + π / 2)‖ ≤ κ) :
    |pos (S.o n) S.φ (S.H n).o| ≤ 1 / 8 * S.R n ^ 2 ∧ lvl (S.o n) S.φ (S.H n).o ≤ -(1 / 4 * S.R n ^ 2) := by
  have hR20 := R_ge S n
  have hrad := (S.H n).radius_bounds (S.a n + S.N n)
  change (S.H n).D / 2 - 11 / 10 * S.R n ≤ _ ∧ _ ≤ (S.H n).D / 2 + 11 / 10 * S.R n at hrad
  rw [← R_sq S n] at hrad
  have hpol := (S.H n).c_polar (S.a n + S.N n)
  set r := ‖(S.H n).c (S.a n + S.N n) - (S.H n).o‖
  set R := S.R n
  have r1 : r ≤ R ^ 2 := by nlinarith [hrad.2]
  have r2 : 2 / 5 * R ^ 2 ≤ r := by nlinarith [hrad.1]
  have r0 : 0 ≤ r := norm_nonneg _
  have hO : (S.H n).o - S.o n = -(r • e ((S.H n).φ (S.a n + S.N n))) := by
    rw [← hpol, Runs.o]
    abel
  have b3 := inner_near b2 S.φ
  have b4 := abs_le.1 (inner_near b2 (S.φ + π / 2))
  rw [show S.φ - (S.φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, sub_zero] at b3
  rw [sub_self, Real.cos_zero] at b4
  constructor
  · rw [pos, hO, inner_neg_left, real_inner_smul_left, real_inner_comm, abs_neg, abs_mul, abs_of_nonneg r0, mul_comm]
    exact mul_le_mul (b3.trans hκ) r1 r0 (by norm_num)
  · rw [lvl, hO, inner_neg_left, real_inner_smul_left, real_inner_comm]
    have h1 := mul_le_mul_of_nonneg_left (by linarith [b4.1] : 7 / 8 ≤ (inner ℝ (e (S.φ + π / 2)) (e ((S.H n).φ (S.a n + S.N n))) : ℝ)) r0
    have h2 := sq_nonneg R
    linarith
theorem under_hull {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : R2d, |pos (S.o n) S.φ z| ≤ M * S.R n → -(M * S.R n) ≤ lvl (S.o n) S.φ z →
    lvl (S.o n) S.φ z ≤ -(ε * S.R n) → z ∈ hull (S.A n) := by
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ κ ≤ ε ∧ κ ≤ M / 4 :=
    ⟨min (1 / 8) (min ε (M / 4)), lt_min (by norm_num) (lt_min hε (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  filter_upwards [near S (M := 4 * M) (by positivity) hκ0, ev_R S (1 / M), ev_R S (88 * M)] with n h1 h2 h3 z hp hl1 hl2
  have hR := R_pos S n
  rw [div_le_iff₀ hM] at h2
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, 3 * (M * S.R n) ≤ m ∧ (m : ℝ) < 3 * (M * S.R n) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨-, -, p3⟩ := h1 (S.a n + S.N n + m) (by push_cast; rw [add_sub_cancel_left, Nat.abs_cast]; linarith)
  obtain ⟨-, -, q3⟩ := h1 (S.a n + S.N n - m) (by push_cast; rw [sub_sub_cancel_left, abs_neg, Nat.abs_cast]; linarith)
  obtain ⟨-, b2, -⟩ := h1 (S.a n + S.N n) (by push_cast; rw [sub_self, abs_zero]; positivity)
  obtain ⟨p4, p5⟩ := coords p3
  obtain ⟨q4, q5⟩ := coords q3
  push_cast at p4 q4
  rw [show (S.a n + S.N n : ℝ) - (S.a n + S.N n + m) = -m by ring] at p4
  rw [show (S.a n + S.N n : ℝ) - (S.a n + S.N n - m) = m by ring] at q4
  obtain ⟨o1, o2⟩ := centre_low S hκ1 b2
  exact under_core (convex_convexHull ℝ _) hM hR hκ0 hκ2 hκ3 h3 m1 (S.H n).o_mem_hull ((S.H n).c_mem_hull _) ((S.H n).c_mem_hull _) p4 p5 q4 q5 o1 o2 hp hl1 hl2
end Ge
theorem hullLocal : HullLocal := by
  intro S M ε hM hε
  filter_upwards [Ge.hull_under S hM hε, Ge.under_hull S hM hε] with n h1 h2 z hz
  exact ⟨h2 z hz, fun h => h1 z h hz⟩
end
end E99Hoop.Block
end

section -- E99Hoop.Slim.S12.RimSlab
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S12
noncomputable section
open Box.Mo
namespace Rs
def fr (z₀ : R2d) (φ t : ℝ) : R2d ≃ᵃⁱ[ℝ] R2d := ((shift (-z₀)).trans (Box.Mo.turn (-φ))).trans (shift !₂[0, t])
variable {z₀ : R2d} {φ t : ℝ}
theorem fr_coord (z : R2d) : fr z₀ φ t z 0 = pos z₀ φ z ∧ fr z₀ φ t z 1 = lvl z₀ φ z + t := by
  change (!₂[0, t] + rot (-φ) (-z₀ + z)) 0 = _ ∧ (!₂[0, t] + rot (-φ) (-z₀ + z)) 1 = _
  rw [Price.pos_eq, Price.lvl_eq]
  constructor <;> simp [rot] <;> ring
theorem fr_slab {l a c a' c' : ℝ} (ha : a + t = a') (hc : c + t = c') : fr z₀ φ t '' slab z₀ φ l a c = slab 0 0 l a' c' :=
  image_eq_of fun z => by
    obtain ⟨h0, h1⟩ := fr_coord (z₀ := z₀) (φ := φ) (t := t) z
    rw [mem_slab, mem_slab, Price.pos_eq, Price.lvl_eq]
    simp only [PiLp.zero_apply, sub_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, h0, h1, ← ha, ← hc, add_le_add_iff_right]
theorem fr_lattice (θ : ℝ) (o : R2d) : fr z₀ φ t '' unitLattice θ o = unitLattice (θ - φ) (!₂[0, t] + rot (-φ) (-z₀ + o)) := by
  rw [sub_eq_add_neg, ← shift_lattice, ← turn_lattice, ← shift_lattice, Set.image_image, Set.image_image]
  rfl
end Rs
open Rs
theorem rimSlab_of (h : RimFlat) : RimSlab := by
  obtain ⟨C, hC, η₀, hη₀, h⟩ := h
  refine ⟨C, hC, η₀, hη₀, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨r, hr, R₁, h⟩ := h τ₀ hτ₀ η hη hη1
  refine ⟨r, hr, R₁, fun Y 𝒯 z₀ φ ℓ k m θ τ x₀ o hs hd ha h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have hc := fr_coord (z₀ := z₀) (φ := φ) (t := k + 1)
  have key := h (mv (fr z₀ φ (k + 1)) Y) (mvT (fr z₀ φ (k + 1)) 𝒯) ℓ k m (θ - φ) τ x₀ (!₂[0, k + 1] + rot (-φ) (-z₀ + o)) (sep_mv hs) (isDelaunay_mv hd)
    (fun T hT => by
      obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
      exact admissibleF_mv (ha S hS)) h1 h2 h3
    (fun w hw h => by
      rw [hull_mv] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(hc z).1] at h
      rw [(hc z).2]
      linarith [h4 z hz h])
    (fun w w1 w2 w3 => by
      obtain ⟨z, rfl⟩ := (fr z₀ φ (k + 1)).surjective w
      rw [(hc z).1] at w1
      rw [(hc z).2] at w2 w3
      rw [hull_mv]
      exact ⟨z, h5 (mem_slab.2 ⟨w1, by linarith, by linarith⟩), rfl⟩)
    (by
      rw [← fr_lattice, ← fr_slab (z₀ := z₀) (φ := φ) (t := k + 1) (a := 9 - 4 * k) (c := -(2 * k + 1)) (by ring) (by ring)]
      exact fits_mv h6)
    (fun j hj => by
      obtain ⟨q, q1, q2, q3, q4⟩ := h7 j hj
      refine ⟨_, mem_mv_of q1, ?_, by rwa [(hc q).1], by rw [(hc q).2]; linarith⟩
      rw [hull_mv]
      exact ((fr z₀ φ (k + 1)).toHomeomorph.image_frontier (hull Y)).subset ⟨q, q2, rfl⟩) h8 h9
  rwa [← fr_slab (z₀ := z₀) (φ := φ) (t := k + 1) (a := -(4 * k + 1)) (c := η) (by ring) (by ring), exIn_mv hd] at key
end
end E99Hoop.Slim.S12
end

section -- E99Hoop.Slim.S12.Window
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S12
namespace Wi
theorem one_le_dist {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hr : HasRow X) {p q : R2d} (hp : p ∈ X) (hq : q ∈ unitLattice 0 0) (hq1 : 0 < q 1) :
    1 ≤ dist p q := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hp1 := hy p hp
  by_cases hpL : p ∈ unitLattice 0 0
  · exact sep_unitLattice 0 0 p hpL q hq (by rintro rfl; linarith)
  obtain ⟨a, b, rfl⟩ := hq
  have far : ∀ m : ℤ, 1 ≤ (p 0 - m) ^ 2 + p 1 ^ 2 := fun m => by
    have h1 := hs p hp _ (hr m) (by rintro rfl; exact hpL ⟨m, 0, by apply ext2 <;> simp⟩)
    have h2 := dist_sq_eq p !₂[(m : ℝ), 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at h2
    nlinarith
  rw [← one_le_sq_iff₀ dist_nonneg, dist_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, zero_add, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
    Real.sin_pi_div_three, mul_one, mul_zero] at hq1 ⊢
  have hb : 0 < b := by exact_mod_cast pos_of_mul_pos_left hq1 (by positivity)
  rcases (show 1 ≤ b by omega).eq_or_lt with rfl | hb2
  · have h1 := far a
    have h2 := far (a + 1)
    push_cast at h2 ⊢
    nlinarith [mul_nonneg h30.le (neg_nonneg.2 hp1)]
  · have hb3 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith [sq_nonneg (p 0 - (a + b * (1 / 2))), mul_le_mul_of_nonneg_right hb3 h30.le]
end Wi
open Zigzag.Ch in
theorem wallWindow_of (h : SkinCount) : WallWindow := by
  classical
  obtain ⟨C, hC, h⟩ := h
  intro τ c o X hr hX δ κ B M hδ hκ hκB
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hwall, hcost⟩ := hX (δ / 2) (by linarith) (1 + |M| + 21 / κ + 4 * C / δ)
  obtain ⟨hs, hy, hl⟩ := id hwall
  have a1 := abs_nonneg M
  have a2 : 0 < 21 / κ := by positivity
  have a3 : 0 ≤ 4 * C / δ := by positivity
  have big : ∀ x, 0 ≤ x → x ≤ 1 + |M| + 21 / κ + 4 * C / δ → x * (T + K + 1) ≤ N := fun x _ hx =>
    (mul_le_mul_of_nonneg_right hx (by linarith)).trans hMN
  have hNM : M ≤ N := by nlinarith [big (1 + |M|) (by linarith) (by linarith), le_abs_self M]
  have hK1 : 1 ≤ K := by linarith
  have hN1 : 1 ≤ N := by linarith [big 1 zero_le_one (by linarith)]
  have hκN : T + K + 20 ≤ κ * N := by
    have h1 := mul_le_mul_of_nonneg_left (big (21 / κ) a2.le (by linarith)) hκ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at h1
    linarith
  have hBN : κ * N ≤ B * N := mul_le_mul_of_nonneg_right hκB hN.le
  have herr : C * (N / K + T + K + 1) ≤ δ / 2 * N := by
    have h1 := mul_le_mul_of_nonneg_left (big (4 * C / δ) a3 (by linarith)) hδ.le
    have h2 : C * (N / K) ≤ δ / 4 * N := by
      rw [← mul_div_assoc, div_le_iff₀ hK]
      have := mul_le_mul_of_nonneg_left (by linarith : 4 * C / δ ≤ K) hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at this
      nlinarith
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at h1
    linarith
  obtain ⟨Z, hSZ, hZ, hsat⟩ := exists_saturated (S := X ∪ {p | p ∈ unitLattice 0 0 ∧ 0 < p 1}) (by
    rintro p (hp | ⟨hp, hp1⟩) q (hq | ⟨hq, hq1⟩) hne
    · exact hs p hp q hq hne
    · exact Wi.one_le_dist hs hy hr hp hq hq1
    · rw [dist_comm]
      exact Wi.one_le_dist hs hy hr hq hp hp1
    · exact sep_unitLattice 0 0 p hp q hq hne)
  have ht : ∀ x y : R2d, |x 1 - y 1| ≤ dist x y := fun x y => by simpa [Price.lvl_eq] using abs_lvl_sub_le 0 0 x y
  have up : ∀ z ∈ Z, 1 ≤ z 1 → z ∈ unitLattice 0 0 := fun z hz h1 => by
    obtain ⟨q, hq, hd⟩ := Floor.exists_site_lt 0 0 z
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inr ⟨hq, by linarith [(abs_le.1 (ht z q)).2]⟩)) hd]
  have low : ∀ z ∈ Z, z 1 < -(T + 1) → z ∈ unitLattice τ o := fun z hz h1 => by
    obtain ⟨q, hq, hd⟩ := Floor.exists_site_lt τ o z
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inl ((hl q (by linarith [(abs_le.1 (ht z q)).1])).2 hq))) hd]
  set z₀ : R2d := !₂[s + N / 2, 0] with hz₀
  have z0 : z₀ 0 = s + N / 2 := by simp [hz₀]
  have z1 : z₀ 1 = 0 := by simp [hz₀]
  have mem : ∀ {z : R2d} {l a c : ℝ}, z ∈ slab z₀ 0 l a c ↔ |z 0 - (s + N / 2)| ≤ l ∧ a ≤ z 1 ∧ z 1 ≤ c := by
    intro z l a c
    simp [mem_slab, Price.pos_eq, Price.lvl_eq, z0, z1]
  set U := slab z₀ 0 (N / 2 + 20) (-(B * N) - 20) (B * N + 20) with hU
  set ρ : ℝ := N / 2 + 20 + (B * N + 20) with hρ
  have hUb : U ⊆ Metric.closedBall z₀ ρ := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := mem.1 hz
    have h4 := Price.dist_le_pos_lvl z₀ 0 z z₀
    simp only [Price.pos_eq, Price.lvl_eq, z0, z1, sub_self, neg_zero, add_zero, sub_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add] at h4
    exact Metric.mem_closedBall.2 (h4.trans (add_le_add h1 (abs_le.2 ⟨by linarith, h3⟩)))
  have hcov : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Z, dist x y ≤ 1 := fun _ _ x _ => (hsat x).imp fun _ h => ⟨h.1, h.2.le⟩
  have hR : ρ + 3 ≤ ρ + 4 := by linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region hZ ⟨z₀, mem.2 ⟨by rw [z0, sub_self, abs_zero]; linarith, by linarith, by linarith⟩⟩ hUb hR hcov
  have hreg := hd.region hZ hUb hR hcov hY
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => ((hY y).1 hy).1
  have hUY : ∀ z ∈ Z, z ∈ U → z ∈ Y := fun z hz hzU => (hY z).2 ⟨hz, by linarith [Metric.mem_closedBall.1 (hUb hzU)]⟩
  have hcl : CleanOn 𝒯 U := ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => by simpa using hreg.1 z hz⟩
  have hsY : Sep (Y : Set R2d) := hZ.mono fun y hy => hYZ y (Finset.mem_coe.1 hy)
  have zero : ∀ S ∈ 𝒯, centroid S ∈ slab z₀ 0 (N / 2) (-(B * N)) (B * N) → (8 < centroid S 1 ∨ centroid S 1 < -(T + 8)) → exF S = 0 := by
    intro S hS hc hv
    have hc' := Price.centroid_mem_hull (hd.triple S hS).2.1
    have hcU : centroid S ∈ U := Price.slab_mono (by linarith) (by linarith) (by linarith) hc
    have hA := (hreg.2 S hS ⟨_, hc', hcU⟩).1
    obtain ⟨a, haS⟩ : S.Nonempty := Finset.card_pos.1 (by rw [(hd.triple S hS).2.1]; norm_num)
    have haZ := hYZ a ((hd.triple S hS).1 haS)
    have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 haS)) hc'
    have h2 := Metric.mem_closedBall.1 (hUb hcU)
    have h3 := abs_le.1 ((ht a _).trans h1)
    have near : ∀ x : R2d, dist x a ≤ 2 → dist x z₀ ≤ ρ + 4 := fun x hx => by linarith [dist_triangle x a z₀, dist_triangle a (centroid S) z₀]
    rcases hv with hv | hv
    · have haP := up a haZ (by linarith)
      refine exF_eq_zero (θ := 0) (hd.dtri hS) hA haS (fun y hy hya => ?_) (fun x hx hxa => ?_) <;> rw [unitLattice_eq_of_mem haP] at *
      · exact up y (hYZ y hy) (by linarith [(abs_le.1 (ht y a)).1])
      · exact (hY x).2 ⟨hSZ (Or.inr ⟨hx, by linarith [(abs_le.1 (ht x a)).1]⟩), near x hxa⟩
    · have haP := low a haZ (by linarith)
      refine exF_eq_zero (θ := τ) (hd.dtri hS) hA haS (fun y hy hya => ?_) (fun x hx hxa => ?_) <;> rw [unitLattice_eq_of_mem haP] at *
      · exact low y (hYZ y hy) (by linarith [(abs_le.1 (ht y a)).2])
      · exact (hY x).2 ⟨hSZ (Or.inl ((hl x (by linarith [(abs_le.1 (ht x a)).2])).2 hx)), near x hxa⟩
  refine ⟨Y, 𝒯, z₀, N, hNM, hN1, hsY, hd, hcl.hp_mono (Price.slab_mono (by linarith) (by linarith) (by linarith)), fun y hy => ?_, fun y hy => ?_,
    fun S hS hc hv => zero S hS hc ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem.1 hy
    exact ⟨fun h => up y (hYZ y h) (by linarith), fun h => hUY y (hSZ (Or.inr ⟨h, by linarith⟩)) (mem.2 ⟨by linarith, by linarith, by linarith⟩)⟩
  · obtain ⟨h1, h2, h3⟩ := mem.1 hy
    exact ⟨fun h => low y (hYZ y h) (by linarith), fun h => hUY y (hSZ (Or.inl ((hl y (by linarith)).2 h))) (mem.2 ⟨by linarith, by linarith, by linarith⟩)⟩
  · have e1 : lvl z₀ 0 (centroid S) = centroid S 1 := by simp [Price.lvl_eq, z1]
    rw [e1] at hv
    exact (le_abs'.1 hv).symm.imp (fun h => by linarith) fun h => by linarith
  have key := h τ o X Y 𝒯 T K s N hT hK1 hN1 hwall hsY hd (hcl.hp_mono fun z hz => ?_) fun p h1 h2 h3 h4 => ⟨fun hp => ?_, fun hp h5 => ?_, fun hp h5 => ?_⟩
  · refine (Finset.sum_subset (fun S hS => ?_) fun S hS hS' => ?_).symm.trans_le (key.trans (by linarith))
    · simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hS
      obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := hS
      exact Finset.mem_filter.2 ⟨h0, mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    · obtain ⟨h0, h1⟩ := Finset.mem_filter.1 hS
      refine zero S h0 h1 (by_contra fun hcon => ?_)
      rw [not_or, not_lt, not_lt] at hcon
      have h2 := abs_le.1 (mem.1 h1).1
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hS'
      exact hS' ⟨h0, ⟨by linarith, by linarith⟩, hcon.2, hcon.1⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact hUY p (hSZ hp) (mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  · exact low p (hYZ p hp) (by linarith)
  · exact up p (hYZ p hp) (by linarith)
end E99Hoop.Slim.S12
end

section -- E99Hoop.Lattice.Start
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem two_leg_mem {j k : Fin 3} (hjk : j ≠ k) {r : ℝ} {a b : ℕ} (ha : (a : ℝ) ≤ 2 * r / 3) (hb : (b : ℝ) ≤ 2 * r / 3) :
    a • E j + b • E k ∈ HX (4 / 3 * r) := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [mem_HX_iff]
  fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> simp only [abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
theorem exists_path {r : ℝ} {n : G} (hn : n ∈ HX r) : ∃ (j k : Fin 3) (a b : ℕ), n = a • E j + b • E k ∧
    (∀ s ≤ a, s • E j ∈ HX (4 / 3 * r)) ∧ ∀ s ≤ b, a • E j + s • E k ∈ HX (4 / 3 * r) := by
  have key : ∀ (j k : Fin 3) (a b : ℤ), j ≠ k → 0 ≤ a → 0 ≤ b → (a : ℝ) ≤ 2 * r / 3 → (b : ℝ) ≤ 2 * r / 3 → n = a • E j + b • E k →
      ∃ (j k : Fin 3) (a b : ℕ), n = a • E j + b • E k ∧ (∀ s ≤ a, s • E j ∈ HX (4 / 3 * r)) ∧ ∀ s ≤ b, a • E j + s • E k ∈ HX (4 / 3 * r) := by
    intro j k a b hjk ha hb ha' hb' h
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [Int.cast_natCast] at ha' hb'
    have hr0 : (0 : ℝ) ≤ 2 * r / 3 := (Nat.cast_nonneg a).trans ha'
    refine ⟨j, k, a, b, by simpa using h, fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := two_leg_mem hjk (a := s) (b := 0) (r := r) (le_trans (by exact_mod_cast hs) ha') (by simpa using hr0)
      simpa using h1
    · exact two_leg_mem hjk ha' (le_trans (by exact_mod_cast hs) hb')
  obtain ⟨p, q⟩ := n
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  simp only [abs_le] at h1 h2 h3
  by_cases c1 : 0 ≤ p ∧ 0 ≤ q
  · refine key 0 1 p q (by decide) c1.1 c1.2 (by linarith [h1.2, h3.2]) (by linarith [h2.2, h3.2]) ?_
    ext <;> simp
  · by_cases c2 : p ≤ q
    · have hp : p ≤ 0 := by
        by_contra h
        exact c1 ⟨by omega, by omega⟩
      refine key 1 2 (q - p) (-p) (by decide) (by omega) (by omega) (by push_cast; linarith [h1.1, h2.2]) (by push_cast; linarith [h1.1, h3.1]) ?_
      ext <;> simp
    · have hq : q ≤ 0 := by
        by_contra h
        exact c1 ⟨by omega, by omega⟩
      refine key 0 2 (p - q) (-q) (by decide) (by omega) (by omega) (by push_cast; linarith [h1.2, h2.1]) (by push_cast; linarith [h2.1, h3.1]) ?_
      ext <;> simp
theorem smul_E_injective (j : Fin 3) (n : G) : Function.Injective fun s : ℕ => n + s • E j := by
  intro s t h
  have h1 : s • E j = t • E j := add_left_cancel h
  have h2 := hN_smul_E s j
  rw [h1, hN_smul_E] at h2
  omega
theorem sum_line_le {D : ℝ} {μ : G → ℝ} (h0 : ∀ n, 0 ≤ μ n) (j : Fin 3) (n : G) (t : ℕ) (h : ∀ s ≤ t, n + s • E j ∈ HX D) :
    ∑ s ∈ Finset.range t, μ (n + s • E j) ≤ ∑ m ∈ HX D, μ m := by
  rw [← Finset.sum_image (s := Finset.range t) (g := fun s => n + s • E j) (f := μ) (fun _ _ _ _ hab => smul_E_injective j n hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => h0 m
  intro m hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
  exact h s (Finset.mem_range.1 hs).le
theorem zt_zero (k : Fin 3) : zt 0 k = 1 := by simp [zt, ph]
theorem path_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → 1 ≤ D → ∀ (i : Fin 3) {n : G} {r : ℝ},
    n ∈ HX r → 4 / 3 * r ≤ D → ‖wv δ u i n - wv δ u i 0‖ ≤ C * D * (|δ 0| + ∑ m ∈ HX D, μ m) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  have hL0 := hL.L0
  have hZ0 := hZ.1
  refine ⟨2 * (L + 2 * Z + 1), by positivity, fun {D δ u μ} hW hD i n r hn hr => ?_⟩
  set M := ∑ m ∈ HX D, μ m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  obtain ⟨j, k, a, b, rfl, ha, hb⟩ := exists_path hn
  have ha1 : ∀ s ≤ a, 0 + s • E j ∈ HX D := fun s hs => by rw [zero_add]; exact HX_mono hr (ha s hs)
  have hb1 : ∀ s ≤ b, a • E j + s • E k ∈ HX D := fun s hs => HX_mono hr (hb s hs)
  have aD : (a : ℝ) ≤ D := by
    have h1 := ha1 a le_rfl
    rw [zero_add, mem_HX, hN_smul_E] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have bD : (b : ℝ) ≤ D := by
    have h1 := hN_add (a • E j + b • E k) (-(a • E j))
    rw [hN_neg, add_neg_cancel_comm, hN_smul_E, hN_smul_E] at h1
    have h2 := mem_HX.1 (hb1 b le_rfl)
    have h3 := mem_HX.1 (ha1 a le_rfl)
    rw [zero_add, hN_smul_E] at h3
    have h4 : ((2 * b : ℤ) : ℝ) ≤ hN (a • E j + b • E k) + ((2 * a : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 h4
    linarith
  set g : ℝ → ℂ := fun d => zt d (i - k) ^ b * (chi d : ℂ) with hg
  have sg : Sy g 1 (L + b * Z) := by
    have := hL.mulLip (f := fun d => zt d (i - k) ^ b) (A := 1) (F := b * Z) (fun d => by rw [norm_pow, norm_zt, one_pow]) (pow_zt_lip hZ _ _)
    simpa using this
  have s1 := V_steps hW hZ i k (a • E j) b hb1 hL
  have s2 := V_steps hW hZ i j 0 a ha1 sg
  rw [zero_add] at s2
  have aZ : (a : ℝ) * Z ≤ D * Z := by gcongr
  have bZ : (b : ℝ) * Z ≤ D * Z := by gcongr
  have LD : L + 1 ≤ (L + 1) * D := le_mul_of_one_le_right (by positivity) hD
  have b1 : ∑ s ∈ Finset.range b, (L + b * Z * 1 + 1) * μ (a • E j + s • E k) ≤ (L + 2 * Z + 1) * D * M := by
    rw [← Finset.mul_sum]
    refine mul_le_mul ?_ (sum_line_le hW.nonneg k _ b hb1) (Finset.sum_nonneg fun _ _ => hW.nonneg _) (by positivity)
    nlinarith
  have b2 : ∑ s ∈ Finset.range a, (L + b * Z + a * Z * 1 + 1) * μ (0 + s • E j) ≤ (L + 2 * Z + 1) * D * M := by
    rw [← Finset.mul_sum]
    refine mul_le_mul ?_ (sum_line_le hW.nonneg j _ a ha1) (Finset.sum_nonneg fun _ _ => hW.nonneg _) (by positivity)
    nlinarith
  have s3 : ‖V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0‖ ≤ 2 * D * Z * |δ 0| := by
    have e1 : V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0 =
        ((zt (δ 0) (i - j) ^ a - 1) * zt (δ 0) (i - k) ^ b + (zt (δ 0) (i - k) ^ b - 1)) * wv δ u i 0 := by
      simp only [V, wv, hg]
      ring
    have h1 : ∀ (l : Fin 3) (t : ℕ), ‖zt (δ 0) l ^ t - 1‖ ≤ t * Z * |δ 0| := fun l t => by
      have := pow_zt_lip hZ l t (δ 0) 0
      rwa [zt_zero, one_pow, sub_zero] at this
    have h2 : ‖wv δ u i 0‖ ≤ 1 := by
      rw [wv, norm_mul, hW.unit, mul_one]
      exact hL.bd _
    rw [e1, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_pow, norm_zt, one_pow, mul_one]
    have c1 := (h1 (i - j) a).trans (mul_le_mul_of_nonneg_right aZ (abs_nonneg _))
    have c2 := (h1 (i - k) b).trans (mul_le_mul_of_nonneg_right bZ (abs_nonneg _))
    linarith
  have e2 : wv δ u i (a • E j + b • E k) - wv δ u i 0 = (V δ u i (fun d => (chi d : ℂ)) (a • E j + b • E k) - V δ u i g (a • E j)) +
      ((V δ u i g (a • E j) - V δ u i (fun d => zt d (i - j) ^ a * g d) 0) + (V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0)) := by
    rw [V_chi]
    ring
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add (s1.trans b1) ((norm_add_le _ _).trans (add_le_add (s2.trans b2) s3))).trans ?_)
  have c1 : 0 ≤ (L + Z + 1) * D * |δ 0| := by positivity
  have c2 : 0 ≤ D * |δ 0| * Z := by positivity
  have c3 : 0 ≤ D * |δ 0| * (L + 1) := by positivity
  linarith
theorem rel_self (θ : ℝ) (o : R2d) (i : Fin 3) (z : R2d) : rel θ o θ o i z = 1 := by simp [rel]
theorem nd_zero (θ : ℝ) (x : R2d) : nd θ x 0 = x := by simp [nd]
set_option maxHeartbeats 800000 in
theorem start_fit : ∃ Λ₂ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (R Q : ℝ), 1000 ≤ R → 0 ≤ Q →
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (x : R2d), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x R) →
    Λ₂ * exMeet 𝒯 (Metric.closedBall x R) ≤ Q → ∃ (θ : ℝ) (o : R2d), GoodOn Y θ o (net θ x R) (C * (Q * R) * R ^ 2) := by
  obtain ⟨Kl, hKl, hloc⟩ := locRigid
  obtain ⟨Kw, hKw, hwav⟩ := wavesExist locRigid coverOfClean
  obtain ⟨Cs, hCs, hsum⟩ := sumLocEx
  obtain ⟨Cp, hCp, hpath⟩ := path_le
  have hKw0 : 0 < Kw := by linarith
  set C3 : ℝ := Cp * 2 * (2 * Kw + 1) + 2 * Kw with hC3
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨Kl + Kw * Cs, by positivity, 6 * (Kw * (C3 + 1)), by positivity, ?_⟩
  intro R Q hR hQ Y 𝒯 x hY hD hcl hex
  have hR0 : 0 < R := by linarith
  have hex0 : 0 ≤ exMeet 𝒯 (Metric.closedBall x R) := exMeet_nonneg hcl
  have s50 : Metric.closedBall x 50 ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨θ, o, hfit0⟩ := hloc Y 𝒯 x hY hD (WB.CleanOn.mono hcl s50)
  have p1 : 0 ≤ Kw * Cs * exMeet 𝒯 (Metric.closedBall x R) := by positivity
  have p2 : 0 ≤ Kl * exMeet 𝒯 (Metric.closedBall x R) := by positivity
  have h50 : Kl * exMeet 𝒯 (Metric.closedBall x 50) ≤ Q := by
    have := mul_le_mul_of_nonneg_left (WB.exMeet_mono hcl s50) (show 0 ≤ Kl by linarith)
    linarith
  have hfit1 := hfit0.mono h50
  set D := 3 / 2 * R + 3 with hDd
  have hsub : Metric.closedBall x (3 / 5 * D + 62) ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by rw [hDd]; linarith)
  have hcl' := WB.CleanOn.mono hcl hsub
  obtain ⟨δ, u, μ, hW, hμ, hfit, hconv⟩ := hwav Y 𝒯 x θ o D (by rw [hDd]; linarith) hY hD hcl'
  set M := ∑ n ∈ HX D, μ n with hMd
  have hM : M ≤ Q := by
    rw [hMd, Finset.sum_congr rfl hμ, ← Finset.mul_sum]
    have h1 := hsum Y 𝒯 x θ D (by rw [hDd]; linarith) hD hcl'
    have h2 := WB.exMeet_mono hcl hsub
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCs)) hKw0.le
    linarith
  have z0 : (0 : G) ∈ HX D := zero_mem_HX (by rw [hDd]; linarith)
  have hμ0 : ∀ n ∈ HX D, μ n ≤ Q := fun n hn => (Finset.single_le_sum (fun n _ => hW.nonneg n) hn).trans hM
  obtain ⟨d0, w0⟩ := hfit 0 z0 Q hQ (by rw [nd_zero]; exact hfit1)
  have b0 : Kw * (Q + μ 0) ≤ 2 * Kw * Q := by
    have := mul_le_mul_of_nonneg_left (hμ0 0 z0) hKw0.le
    linarith
  have DR : D ≤ 2 * R := by rw [hDd]; linarith
  have hone : ∀ n ∈ HX (R + 2), ∀ i, ‖wv δ u i n - 1‖ ≤ C3 * (Q * R) := by
    intro n hn i
    have h1 := hpath hW (by rw [hDd]; linarith) i hn (by rw [hDd]; linarith)
    have h2 : Cp * D * (|δ 0| + M) ≤ Cp * (2 * R) * ((2 * Kw + 1) * Q) := by
      have : |δ 0| + M ≤ (2 * Kw + 1) * Q := by linarith [d0.trans b0]
      have : 0 ≤ |δ 0| + M := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ => hW.nonneg n)
      gcongr
    have h3 : 2 * Kw * Q ≤ 2 * Kw * (Q * R) := by
      have : Q ≤ Q * R := le_mul_of_one_le_right hQ (by linarith)
      gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (wv δ u i 0) _).trans ((add_le_add (h1.trans h2) (((w0 i).trans b0).trans h3)).trans (le_of_eq ?_))
    rw [hC3]
    ring
  have hQR : 0 ≤ Q * R := by positivity
  refine ⟨θ, o, goodOn_of_nodes (fun _ => Kw * ((C3 + 1) * (Q * R))) (fun n _ => by positivity) (fun n hn => ?_) ?_⟩
  · have hn2 : ∀ j, n + E j ∈ HX (R + 2) := fun j => by
      have := add_smul_E_mem hn 1 j
      rw [one_smul] at this
      exact HX_mono (by push_cast; linarith) this
    have h1 := hconv θ o (by rw [sub_self, abs_zero]; norm_num) n (HX_mono (by rw [hDd]; linarith) hn)
      (fun j => HX_mono (by rw [hDd]; linarith) (hn2 j)) (C3 * (Q * R)) (by positivity)
      (fun i => by rw [rel_self]; exact hone n (HX_mono (by linarith) hn) i) (fun i j => by rw [rel_self]; exact hone _ (hn2 j) i)
    refine h1.mono (mul_le_mul_of_nonneg_left ?_ hKw0.le)
    have h2 := hμ0 n (HX_mono (by rw [hDd]; linarith) hn)
    have : Q ≤ Q * R := le_mul_of_one_le_right hQ (by linarith)
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc ((HX R).card : ℝ) * (Kw * ((C3 + 1) * (Q * R))) ≤ 6 * R ^ 2 * (Kw * ((C3 + 1) * (Q * R))) :=
          mul_le_mul_of_nonneg_right (card_HX_le (by linarith)) (by positivity)
      _ = _ := by ring
end
end E99Hoop.Lat
end

section -- E99Hoop.Exchange.Block
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
namespace Blk
def bRect (x y a c : ℝ) : Set R2d := {z | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)}
theorem vol_rect (x y : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : volume.real (bRect x y a c) = a * c := by
  rw [measureReal_def, bRect, Floor.rect_volume x y a c ha, ENNReal.toReal_ofReal (mul_nonneg ha hc)]
theorem vol_rect_ne_top (x y : ℝ) {a : ℝ} (c : ℝ) (ha : 0 ≤ a) : volume (bRect x y a c) ≠ ⊤ := by
  rw [bRect, Floor.rect_volume x y a c ha]
  exact ENNReal.ofReal_ne_top
theorem norm_le_abs_add (v : R2d) : ‖v‖ ≤ |v 0| + |v 1| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
theorem vol_tileArea_ne_top {τ : ℝ} {o : R2d} {P : Set R2d} (hP : Tile τ P) {s N t : ℝ} (hN : 0 ≤ N) : volume (tileArea τ o P s N t) ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ (vol_rect_ne_top s (-(t + 1)) (t + 1) hN)
  rintro z ⟨h1, h2, h3, x, -, hx, hx1⟩
  have h4 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans (hP.small _ hx))
  rw [PiLp.sub_apply] at h4
  exact ⟨⟨h1, h2⟩, by linarith [h4.1], by linarith⟩
open Classical in
def piece (X : Set R2d) (a N t : ℝ) : Finset R2d :=
  ((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1).image fun p => p - !₂[a, 0]
section Piece
variable {X : Set R2d} {a N t : ℝ}
theorem mem_piece (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {q : R2d} :
    q ∈ piece X a N t ↔ ∃ p ∈ X, a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1 ∧ -t ≤ p 1 ∧ q = p - !₂[a, 0] := by
  classical
  rw [piece, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨g1, -, -, g4⟩ := (Rep.mem_pts hs hy).1 h1
    exact ⟨p, g1, h2, h3, g4, rfl⟩
  · rintro ⟨p, h1, h2, h3, h4, rfl⟩
    exact ⟨p, Finset.mem_filter.2 ⟨(Rep.mem_pts hs hy).2 ⟨h1, by linarith, by linarith, h4⟩, h2, h3⟩, rfl⟩
theorem sep_piece (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) : Sep (piece X a N t : Set R2d) := by
  intro p hp q hq hne
  obtain ⟨p', hp', -, -, -, rfl⟩ := (mem_piece hs hy).1 (Finset.mem_coe.1 hp)
  obtain ⟨q', hq', -, -, -, rfl⟩ := (mem_piece hs hy).1 (Finset.mem_coe.1 hq)
  rw [dist_sub_right]
  exact hs p' hp' q' hq' fun h => hne (by rw [h])
theorem piece_coords (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {q : R2d} (hq : q ∈ piece X a N t) :
    (1 ≤ q 0 ∧ q 0 ≤ N - 1) ∧ -t ≤ q 1 ∧ q 1 ≤ 0 := by
  obtain ⟨p, hp, h1, h2, h3, rfl⟩ := (mem_piece hs hy).1 hq
  have e0 : (p - !₂[a, 0]) 0 = p 0 - a := by simp
  have e1 : (p - !₂[a, 0]) 1 = p 1 := by simp
  rw [e0, e1]
  exact ⟨⟨by linarith, by linarith⟩, h3, hy p hp⟩
theorem ncard_strip_le (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s S : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h1 : s ≤ a) (h2 : a ≤ s + S) :
    ((strip X s N t).ncard : ℝ) ≤ (piece X a N t).card + 4 * (S + 6) * (t + 1) := by
  classical
  have e1 : strip X s N t = (Rep.pts X s N t : Set R2d) := by
    ext p
    rw [Finset.mem_coe, Rep.mem_pts hs hy]
    rfl
  have e2 : (piece X a N t).card = ((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1).card := by
    rw [piece]
    exact Finset.card_image_of_injective _ sub_left_injective
  rw [e1, Set.ncard_coe_finset, e2]
  have h3 : Rep.pts X s N t ⊆ (((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1) ∪ Rep.pts X s (S + 2) t) ∪ Rep.pts X (s + N - 1) 2 t := by
    intro p hp
    obtain ⟨g1, g2, g3, g4⟩ := (Rep.mem_pts hs hy).1 hp
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Rep.mem_pts hs hy, Rep.mem_pts hs hy, Rep.mem_pts hs hy]
    rcases lt_or_ge (p 0) (a + 1) with h5 | h5
    · exact Or.inl (Or.inr ⟨g1, g2, by linarith, g4⟩)
    · rcases le_or_gt (p 0) (a + N - 1) with h6 | h6
      · exact Or.inl (Or.inl ⟨⟨g1, by linarith, by linarith, g4⟩, h5, h6⟩)
      · exact Or.inr ⟨g1, by linarith, by linarith, g4⟩
  have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h5 := (Nat.cast_le (α := ℝ)).2 h4
  rw [Nat.cast_add, Nat.cast_add] at h5
  have h6 := Rep.card_pts_le (s := s) (N := S + 2) (D := t) hs hy (by linarith) ht
  have h7 := Rep.card_pts_le (s := s + N - 1) (N := 2) (D := t) hs hy (by norm_num) ht
  linarith
theorem bad_subset {τ τ' : ℝ} {o o' q c : R2d} {P : Set R2d} {T s S B η δ ε : ℝ} (hP : Tile τ' P) (hX : IsWallBelow (unitLattice τ o) X T)
    (hT : 2 ≤ T) (hTt : T ≤ t) (htB : t ≤ B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    (hη : 0 ≤ η) (hN : 0 ≤ N) (h1 : s ≤ a) (h2 : a ≤ s + S) (hmap : ∀ x ∈ unitLattice τ' o', mo q (τ - τ') c x ∈ unitLattice τ o)
    (hnear : ∀ x : R2d, ‖x‖ ≤ N + B + η + 10 → ‖mo q (τ - τ') c x - x - !₂[a, δ]‖ ≤ ε) :
    blockBad τ' o' P N B η (piece X a N t) ⊆ mo q (τ - τ') c ⁻¹'
      (((bRect (a - 4) 0 (N + 8) (η + δ + ε) ∪ bRect (s - 4) (-(B + 4)) (S + 7) (B + 4)) ∪ bRect (s + N - 3) (-(B + 4)) (S + 7) (B + 4)) ∪
        tileArea τ o (rot (τ - τ') '' P) s N t) := by
  rintro z ⟨⟨z1, z2⟩, ⟨z3, z4⟩, x, hx, hzx, hcase⟩
  have hsmall := hP.small _ hzx
  have d0 := abs_le.1 ((Rep.abs_coord_zero_le (z - x)).trans hsmall)
  have d1 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans hsmall)
  rw [PiLp.sub_apply] at d0 d1
  have crd : ∀ y : R2d, -4 ≤ y 0 → y 0 ≤ N + 4 → -(B + 4) ≤ y 1 → y 1 ≤ η + 1 →
      ‖mo q (τ - τ') c y - y - !₂[a, δ]‖ ≤ ε ∧ |mo q (τ - τ') c y 0 - y 0 - a| ≤ ε ∧ |mo q (τ - τ') c y 1 - y 1 - δ| ≤ ε := by
    intro y y1 y2 y3 y4
    have hy' : ‖y‖ ≤ N + B + η + 10 := by
      have b0 : |y 0| ≤ N + 4 := abs_le.2 ⟨by linarith, y2⟩
      have b1 : |y 1| ≤ B + η + 4 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [norm_le_abs_add y]
    have h3 := hnear y hy'
    have h4 := (Rep.abs_coord_zero_le _).trans h3
    have h5 := (Rep.abs_coord_one_le _).trans h3
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4 h5
    exact ⟨h3, h4, h5⟩
  obtain ⟨-, k0, k1⟩ := crd z (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨m, m0, m1⟩ := crd x (by linarith [d0.2]) (by linarith [d0.1]) (by linarith [d1.2]) (by linarith [d1.1])
  rw [abs_le] at k0 k1 m0 m1
  rw [Set.mem_preimage]
  set y := mo q (τ - τ') c z with hyd
  rcases lt_or_ge 0 (y 1) with hy0 | hy0
  · exact Or.inl (Or.inl (Or.inl ⟨⟨by linarith [k0.1], by linarith [k0.2]⟩, hy0.le, by linarith [k1.2]⟩))
  have hyB : -(B + 4) ≤ y 1 := by linarith [k1.1]
  rcases le_or_gt (y 0) (s + S + 3) with hl | hl
  · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith [k0.1], by linarith⟩, hyB, by linarith⟩))
  rcases le_or_gt (s + N - 3) (y 0) with hr | hr
  · exact Or.inl (Or.inr ⟨⟨hr, by linarith [k0.2]⟩, hyB, by linarith⟩)
  refine Or.inr ⟨by linarith [k0.1], by linarith, hy0, mo q (τ - τ') c x, hmap x hx, ⟨z - x, hzx, (mo_sub _ _ _ _ _).symm⟩, ?_⟩
  rcases hcase with ⟨p, hp, hd⟩ | h3 | h3 | h3
  · obtain ⟨p', hp', -, -, p3, rfl⟩ := (mem_piece hX.1 hX.2.1).1 hp
    exact height_ge hX hTt hδ hε hδε hp' p3 (hmap x hx) m hd
  · linarith [m1.1]
  · linarith [k0.2, d0.2]
  · linarith [k0.1, d0.1]
end Piece
end Blk
open Blk
theorem wallBlock (hF : FiniteWall) : WallBlock := by
  intro τ hτ ε hε
  obtain ⟨T, T₁, C, o, X, hT, hTT, hC, hX, hfin⟩ := hF τ (ε / 8) (by positivity)
  obtain ⟨δ, ε', hδ, hδ1, hε', hε1, hδε, hsum⟩ := Rep.exists_delta hε
  obtain ⟨S, hS, hmot⟩ := exists_motion hτ δ hε'
  set M : ℝ := 5 * ε + 2 * (S + 7) * (T₁ + 4) + 4 * (S + 6) * (T₁ + 1) + C with hM
  have hT1 : 2 ≤ T₁ := hT.trans hTT
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 + 4 * M / ε, T₁, by linarith, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 4 * M / ε := by positivity
    linarith
  have hNM : 4 * M ≤ N * ε := by
    have h1 : 4 * M / ε ≤ N := by linarith
    exact (div_le_iff₀ hε).1 h1
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨ρ, hρ, hmo⟩ := hmot (N + T₁ + ε / 2 + 10) (by positivity)
  refine ⟨ρ, hρ, fun τ' o' P hτ' hP => ?_⟩
  have hP₀ : Tile τ (rot (τ - τ') '' P) := by
    have h1 := tile_rot hP (τ - τ')
    rwa [add_sub_cancel] at h1
  obtain ⟨s, t, htT, htT₁, hA⟩ := hfin _ hP₀ N hN1
  obtain ⟨a, q, c, ha0, ha1, hmap, hnear⟩ := hmo τ' o o' s hτ'
  have ht0 : 0 ≤ t := by linarith
  refine ⟨piece X a N t, sep_piece hX.1 hX.2.1, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := piece_coords hX.1 hX.2.1 hp
    exact ⟨h1, by linarith, h3⟩
  have hsub := bad_subset (B := T₁) (η := ε / 2) hP hX hT htT htT₁ hδ.le hε'.le hε1 hδε (by positivity) hN0 ha0 ha1 hmap hnear
  set R₁ := bRect (a - 4) 0 (N + 8) (ε / 2 + δ + ε') with hR₁
  set R₂ := bRect (s - 4) (-(T₁ + 4)) (S + 7) (T₁ + 4) with hR₂
  set R₃ := bRect (s + N - 3) (-(T₁ + 4)) (S + 7) (T₁ + 4) with hR₃
  set A := tileArea τ o (rot (τ - τ') '' P) s N t with hAdef
  have n1 : volume R₁ ≠ ⊤ := vol_rect_ne_top (a - 4) 0 (ε / 2 + δ + ε') (show 0 ≤ N + 8 by linarith)
  have n2 : volume R₂ ≠ ⊤ := vol_rect_ne_top (s - 4) (-(T₁ + 4)) (T₁ + 4) (show 0 ≤ S + 7 by linarith)
  have n3 : volume R₃ ≠ ⊤ := vol_rect_ne_top (s + N - 3) (-(T₁ + 4)) (T₁ + 4) (show 0 ≤ S + 7 by linarith)
  have f1 : volume (R₁ ∪ R₂ ∪ R₃ ∪ A) ≠ ⊤ :=
    measure_union_ne_top (measure_union_ne_top (measure_union_ne_top n1 n2) n3) (vol_tileArea_ne_top hP₀ hN0)
  have v1 : volume.real (blockBad τ' o' P N T₁ (ε / 2) (piece X a N t)) ≤ volume.real (R₁ ∪ R₂ ∪ R₃ ∪ A) := by
    refine ENNReal.toReal_mono f1 ((measure_mono hsub).trans ?_)
    rw [vol_mo_preimage]
  have v2 : volume.real (R₁ ∪ R₂ ∪ R₃ ∪ A) ≤ (N + 8) * (ε / 2 + δ + ε') + (S + 7) * (T₁ + 4) + (S + 7) * (T₁ + 4) + volume.real A := by
    have g1 := measureReal_union_le (μ := volume) (R₁ ∪ R₂ ∪ R₃) A
    have g2 := measureReal_union_le (μ := volume) (R₁ ∪ R₂) R₃
    have g3 := measureReal_union_le (μ := volume) R₁ R₂
    rw [vol_rect _ _ (by linarith) (by positivity), vol_rect _ _ (by linarith) (by linarith)] at g3
    rw [vol_rect _ _ (by linarith) (by linarith)] at g2
    linarith
  have hcount := ncard_strip_le (N := N) hX.1 hX.2.1 hS ht0 ha0 ha1
  have hcount' : √3 / 2 * ((strip X s N t).ncard : ℝ) ≤ √3 / 2 * ((piece X a N t).card : ℝ) + 4 * (S + 6) * (T₁ + 1) := by
    have g1 : √3 / 2 ≤ 1 := by linarith [Rep.sqrt3_le]
    have g2 : 0 ≤ √3 / 2 := by positivity
    have g3 : 4 * (S + 6) * (t + 1) ≤ 4 * (S + 6) * (T₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have g4 : 0 ≤ 4 * (S + 6) * (t + 1) := by positivity
    calc √3 / 2 * ((strip X s N t).ncard : ℝ) ≤ √3 / 2 * ((piece X a N t).card + 4 * (S + 6) * (t + 1)) := mul_le_mul_of_nonneg_left hcount g2
      _ = √3 / 2 * ((piece X a N t).card : ℝ) + √3 / 2 * (4 * (S + 6) * (t + 1)) := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right g1 g4]
  have hsum' : δ + ε' ≤ ε / 8 := by linarith
  have hstrip : (N + 8) * (ε / 2 + δ + ε') ≤ (N + 8) * (ε / 2 + ε / 8) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have key : volume.real (blockBad τ' o' P N T₁ (ε / 2) (piece X a N t)) ≤
      (N + 8) * (ε / 2 + ε / 8) + 2 * ((S + 7) * (T₁ + 4)) + (√3 / 2 * ((piece X a N t).card : ℝ) + 4 * (S + 6) * (T₁ + 1) + N * (w τ - √3 / 4 + ε / 8) + C) := by
    linarith
  refine key.trans ?_
  rw [hM] at hNM
  nlinarith
end
end Exchange
end E99Hoop
end
