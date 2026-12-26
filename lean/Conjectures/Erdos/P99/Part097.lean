import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part056
import Conjectures.Erdos.P99.Part073
import Conjectures.Erdos.P99.Part079
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part094
import Conjectures.Erdos.P99.Part095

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

section -- E99Hoop.Wall.Floor
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Floor
noncomputable section
theorem ramp_comb {T K D₀ θ d : ℝ} {m : ℕ} (hK : 0 < K) (hθ : 0 ≤ θ) (hm : 2 * (T + K - D₀) = m + θ)
    (hd : d ≤ D₀ ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ d = D₀ + i / 2) :
    2 * K * ramp T K d ≤ ∑ k ∈ Finset.range m, (if d ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) + θ * (if d ≤ D₀ + (m : ℝ) / 2 then (1 : ℝ) else 0) +
      2 * (D₀ - T) * (if d ≤ D₀ then (1 : ℝ) else 0) := by
  rcases hd with hd | ⟨i, hi, him, rfl⟩
  · have h1 : ∀ k : ℕ, d ≤ D₀ + (k : ℝ) / 2 := fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    simp only [h1, hd, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_left (ramp_le_one T K d) (show 0 ≤ 2 * K by linarith)
    linarith
  · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have him' : (i : ℝ) ≤ m := by exact_mod_cast him
    have h1 : ∀ k : ℕ, (D₀ + (i : ℝ) / 2 ≤ D₀ + (k : ℝ) / 2) ↔ i ≤ k := fun k => by
      constructor
      · intro h
        have : (i : ℝ) ≤ k := by linarith
        exact_mod_cast this
      · intro h
        have : (i : ℝ) ≤ k := by exact_mod_cast h
        linarith
    have h2 : ∑ k ∈ Finset.range m, (if D₀ + (i : ℝ) / 2 ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) = m - i := by
      simp only [h1]
      rw [Finset.sum_boole]
      have : (Finset.range m).filter (fun k => i ≤ k) = Finset.Ico i m := by
        ext k
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        tauto
      rw [this, Nat.card_Ico, Nat.cast_sub him]
    rw [h2, if_pos ((h1 m).2 him), if_neg (by linarith)]
    have h3 : 0 ≤ (T + K - (D₀ + i / 2)) / K := div_nonneg (by linarith) hK.le
    have h4 : ramp T K (D₀ + i / 2) ≤ (T + K - (D₀ + i / 2)) / K := max_le h3 (min_le_right _ _)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K by linarith)
    have h6 : 2 * K * ((T + K - (D₀ + i / 2)) / K) = 2 * (T + K - (D₀ + i / 2)) := by field_simp
    linarith
theorem sum_levels (N D₀ q E : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) + E) = N * (m * D₀ + (m : ℝ) ^ 2 / 4 + m * q) + m * E := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
theorem algebra_end {N E q D₀ a θ K T m r Q S₁ nm n0 : ℝ} (hN : 0 ≤ N) (hK : 0 < K) (eK : 2 * K = m + θ + 2 * a) (eT : T = D₀ - a) (θ0 : 0 ≤ θ)
    (θ1 : θ < 1) (a1 : 0 ≤ a) (a2 : a < 8.5) (s4 : r * (2 * K * Q) ≤ r * (S₁ + θ * nm + 2 * a * n0))
    (s1 : r * S₁ ≤ N * (m * D₀ + m ^ 2 / 4 + m * q) + m * E) (s2 : θ * (r * nm) ≤ θ * (N * (D₀ + m / 2 + 1 / 4 + q) + E))
    (s3 : 2 * a * (r * n0) ≤ 2 * a * (N * (D₀ + 1 / 4 + q) + E)) : r * Q ≤ N * (T + K / 2 + q) + E + 40 / K * N := by
  have e1 : r * (S₁ + θ * nm + 2 * a * n0) = r * S₁ + θ * (r * nm) + 2 * a * (r * n0) := by ring
  have e2 : r * (2 * K * Q) = 2 * K * (r * Q) := by ring
  rw [e1, e2] at s4
  have e3 : (N * (m * D₀ + m ^ 2 / 4 + m * q) + m * E) + θ * (N * (D₀ + m / 2 + 1 / 4 + q) + E) + 2 * a * (N * (D₀ + 1 / 4 + q) + E) =
      2 * K * (N * (T + K / 2 + q) + E) + N * ((θ - θ ^ 2) / 4 + a / 2 + a ^ 2) := by
    have eK' : K = (m + θ + 2 * a) / 2 := by linarith
    rw [eK', eT]
    ring
  have e4 : (θ - θ ^ 2) / 4 + a / 2 + a ^ 2 ≤ 80 := by nlinarith
  have e5 := mul_le_mul_of_nonneg_left e4 hN
  have e6 : 2 * K * (N * (T + K / 2 + q) + E + 40 / K * N) = 2 * K * (N * (T + K / 2 + q) + E) + N * 80 := by
    field_simp
    ring
  have e7 : 2 * K * (r * Q) ≤ 2 * K * (N * (T + K / 2 + q) + E + 40 / K * N) := by
    rw [e6]
    linarith
  exact le_of_mul_le_mul_left e7 (by linarith)
theorem stretch_ge {b : ℝ} (hw : ExistsWave b) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Set R2d) (o : R2d) (T K s N : ℝ), IsWallBelow (unitLattice (π / 6) o) X (T + 1) → HasRow X → 0 ≤ T → 10 ≤ K → 0 ≤ N →
      (b - 40 / K) * N - C * (T + K + 1) ≤ stretchCost X T K s N := by
  classical
  obtain ⟨C, hC, hlev⟩ := level hw hb
  refine ⟨C, hC, fun X o T K s N hX hr hT hK hN => ?_⟩
  have h30 := s3_pos
  have hK0 : 0 < K := by linarith
  obtain ⟨M, hXM, hF⟩ := exists_filled hX (by linarith) hr
  set j := ⌈2 * (T + 8 + o 1)⌉ with hj
  set D₀ : ℝ := -o 1 + j / 2 with hD₀
  have j1 := Int.le_ceil (2 * (T + 8 + o 1))
  have j2 := Int.ceil_lt_add_one (2 * (T + 8 + o 1))
  have D1 : T + 8 ≤ D₀ := by rw [hD₀]; linarith
  have D2 : D₀ < T + 8.5 := by rw [hD₀]; linarith
  set m := ⌊2 * (T + K - D₀)⌋₊ with hm
  have hm0 : 0 ≤ 2 * (T + K - D₀) := by linarith
  have m1 := Nat.floor_le hm0
  have m2 := Nat.lt_floor_add_one (2 * (T + K - D₀))
  rw [← hm] at m1 m2
  set θ := 2 * (T + K - D₀) - m with hθ
  have θ0 : 0 ≤ θ := by linarith
  have θ1 : θ < 1 := by linarith
  have hfin := strip_finite hX.1 hX.2.1 s N (T + K)
  have hcost : stretchCost X T K s N = N * (√3 / 4 + T + K / 2) - √3 / 2 * ∑ p ∈ hfin.toFinset, ramp T K (-p 1) := by
    rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ hfin]
  set S := hfin.toFinset with hS
  have hSm : ∀ p ∈ S, p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -(T + K) ≤ p 1 := fun p hp => (Set.Finite.mem_toFinset hfin).1 hp
  set n : ℕ → ℝ := fun k => ((S.filter fun p => -p 1 ≤ D₀ + (k : ℝ) / 2).card : ℝ) with hn
  set q := √3 / 4 - b with hq
  set E := C * (T + K + 1) with hE
  have hnk : ∀ k ≤ m, √3 / 2 * n k ≤ N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) + E := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := hlev M o (T + 1 + 1) s N (D₀ + k / 2) hF (by linarith) ⟨-j - k, by rw [hD₀]; push_cast; ring⟩ hN
    have hb : (M ∩ {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).Finite := by
      have h2 := strip_finite (X := M ∩ {p : R2d | p 1 ≤ 0}) (hF.sep.mono Set.inter_subset_left) (fun p hp => hp.2) s N (D₀ + k / 2)
      refine h2.subset ?_
      rintro p ⟨p1, p2, p3, p4, p5⟩
      exact ⟨⟨p1, p5⟩, p2, p3, p4⟩
    have h2 : (S.filter fun p => -p 1 ≤ D₀ + (k : ℝ) / 2).card ≤
        (M ∩ {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ hb
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨p3, p4, p5, -⟩ := hSm p p1
      exact ⟨hXM p3, p4, p5, by linarith, hX.2.1 p p3⟩
    have h3 : n k ≤ ((M ∩ {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -(D₀ + (k : ℝ) / 2) ≤ p 1 ∧ p 1 ≤ 0}).ncard : ℝ) := by
      exact Nat.cast_le.2 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ √3 / 2 by positivity)
    have h5 : C * (D₀ + k / 2 + 1) ≤ E := mul_le_mul_of_nonneg_left (by linarith) hC
    have h6 : N * (D₀ + (k : ℝ) / 2 + 1 / 4 + √3 / 4 - b) = N * (D₀ + (k : ℝ) / 2 + 1 / 4 + q) := by rw [hq]; ring
    rw [h6] at h1
    linarith
  have hsum : 2 * K * ∑ p ∈ S, ramp T K (-p 1) ≤ ∑ k ∈ Finset.range m, n k + θ * n m + 2 * (D₀ - T) * n 0 := by
    have h1 : ∀ p ∈ S, 2 * K * ramp T K (-p 1) ≤
        ∑ k ∈ Finset.range m, (if -p 1 ≤ D₀ + (k : ℝ) / 2 then (1 : ℝ) else 0) + θ * (if -p 1 ≤ D₀ + (m : ℝ) / 2 then (1 : ℝ) else 0) +
          2 * (D₀ - T) * (if -p 1 ≤ D₀ then (1 : ℝ) else 0) := by
      intro p hp
      obtain ⟨p1, p2, p3, p4⟩ := hSm p hp
      refine ramp_comb hK0 θ0 (by linarith) ?_
      by_cases h : -p 1 ≤ D₀
      · exact Or.inl h
      · right
        rw [not_le] at h
        obtain ⟨i, hi⟩ := low_height (D := D₀) hF ⟨-j, by rw [hD₀]; push_cast; ring⟩ (hXM p1) (by linarith)
        have i0 : i < 0 := by
          have : (i : ℝ) < 0 := by linarith
          exact_mod_cast this
        obtain ⟨l, rfl⟩ : ∃ l : ℕ, i = -(l : ℤ) := ⟨i.natAbs, by omega⟩
        push_cast at hi
        refine ⟨l, by omega, Nat.le_floor ?_, by rw [hi]; ring⟩
        linarith
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    simp only [Finset.sum_boole] at h2
    have h3 : n 0 = ((S.filter fun p => -p 1 ≤ D₀).card : ℝ) := by simp [hn]
    rw [h3]
    exact h2
  have s1 : √3 / 2 * ∑ k ∈ Finset.range m, n k ≤ N * (m * D₀ + (m : ℝ) ^ 2 / 4 + m * q) + m * E := by
    rw [Finset.mul_sum, ← sum_levels]
    exact Finset.sum_le_sum fun k hk => hnk k (Finset.mem_range.1 hk).le
  have s2 := mul_le_mul_of_nonneg_left (hnk m le_rfl) θ0
  have s3 := mul_le_mul_of_nonneg_left (hnk 0 (Nat.zero_le _)) (show 0 ≤ 2 * (D₀ - T) by linarith)
  rw [Nat.cast_zero, zero_div, add_zero] at s3
  have s4 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ √3 / 2 by positivity)
  set a := D₀ - T with ha
  have a1 : 8 ≤ a := by linarith
  have a2 : a < 8.5 := by linarith
  have eK : 2 * K = m + θ + 2 * a := by rw [hθ, ha]; ring
  have eT : T = D₀ - a := by rw [ha]; ring
  have fin := algebra_end hN hK0 eK eT θ0 θ1 (by linarith) a2 s4 s1 s2 s3
  rw [hcost]
  have : N * (√3 / 4 + T + K / 2) - (N * (T + K / 2 + q) + E + 40 / K * N) = (b - 40 / K) * N - E := by rw [hq]; ring
  linarith
end
end E99Hoop.Floor
noncomputable section
open E99Hoop.Floor
theorem E99Hoop.cStarFloor {b : ℝ} (h : ExistsWave b) (hb : 0 ≤ b) : CStarFloor b := by
  obtain ⟨C, hC, hst⟩ := stretch_ge h hb
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c ⟨o, X, hr, hX⟩
  by_contra hlt
  rw [not_le] at hlt
  set δ := (b - c) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hwall, hcost⟩ := hX δ hδ0 (max 10 (max (40 / δ) (C / δ)))
  have hP : 0 < T + K + 1 := by linarith
  have h1 := hst X o T K s N (hwall.mono (by linarith)) hr hT ((le_max_left _ _).trans hMK) hN.le
  have h2 : 40 / K ≤ δ := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hMK
    rw [div_le_iff₀ hδ0] at this
    rw [div_le_iff₀ hK]
    linarith
  have h3 : C * (T + K + 1) ≤ δ * N := by
    have h4 := (mul_le_mul_of_nonneg_right ((le_max_right (40 / δ) (C / δ)).trans (le_max_right _ _)) hP.le).trans hMN
    have h5 := mul_le_mul_of_nonneg_left h4 hδ0.le
    rwa [show δ * (C / δ * (T + K + 1)) = C * (T + K + 1) by field_simp] at h5
  have h4 : 40 / K * N ≤ δ * N := mul_le_mul_of_nonneg_right h2 hN.le
  have h5 : b = c + 4 * δ := by rw [hδ]; ring
  have h6 : 0 < δ * N := mul_pos hδ0 hN
  rw [h5] at h1
  nlinarith
end
namespace E99Hoop.Floor
noncomputable section
end
end E99Hoop.Floor
end

section -- E99Hoop.Close.RingBounds
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT planeArea cornerPerimeter)
namespace E99Hoop.Close
open E99Hoop.SecOne
theorem four_pi_mul_area_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    4 * Real.pi * planeArea (convexHull ℝ (X : Set R2d)) ≤ cornerPerimeter X ^ 2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hint := interior_nonempty hX h3
  have h1 := Erdos99Lean.four_pi_mul_le_sq_of_bonnesenR (bonnesenRHull_holds X hne)
  have h2 := Erdos99Lean.convexPerimeter_hull_eq hint
  rw [Erdos99Lean.polyPerimeter_eq_cornerPerimeter hint] at h2
  have e1 : Erdos99.toC ⁻¹' convexHull ℝ (Erdos99.cVerts X : Set ℂ) = convexHull ℝ (X : Set R2d) := by
    ext x
    rw [Set.mem_preimage]
    exact Erdos99Lean.toC_mem_convexHull_iff X x
  have e2 : Erdos99Lean.cornersR (Erdos99Lean.hullCorners (Erdos99.cVerts X)) = X := by
    ext x
    rw [Erdos99Lean.mem_cornersR_hullCorners]
    unfold Erdos99Lean.hullCorners
    rw [Finset.mem_filter, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, inConvexPosition_iff.1 hX _ ?_⟩⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  rw [e1, e2] at h2
  rwa [h2] at h1
theorem iso_defect {R p ξ : ℝ} (hξ : ξ = 2 * Real.pi * R - p) (h0 : 0 ≤ ξ) (hp : 0 ≤ p) :
    p ^ 2 / (4 * Real.pi) ≤ Real.pi * R ^ 2 - R * ξ / 2 := by
  have hpi := Real.pi_pos
  have hp' : p = 2 * Real.pi * R - ξ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ ξ * p := mul_nonneg h0 hp
  rw [hp'] at h1 ⊢
  nlinarith
namespace Ring
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem cornerPerimeter_eq : cornerPerimeter X = X.card := by
  unfold Erdos99Lean.cornerPerimeter
  rw [Finset.sum_congr rfl (fun a ha => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← dist_eq_norm, dist_comm]
  exact h.unit (isSide_polySucc h.cell.2.1 h.cell.three_le ha)
theorem card_in_le : ((A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card : ℝ) * (√3 / 2) ≤
    (X.card : ℝ) ^ 2 / (4 * Real.pi) + (√3)⁻¹ * X.card + Real.pi / 3 := by
  have h1 := Erdos99Lean.card_mul_le_cap (lex_sep h.lex) (Finset.filter_subset (fun x => x ∈ convexHull ℝ (X : Set R2d)) A) h.cell.2.1 h.cell.three_le
    (fun y hy => (Finset.mem_filter.1 hy).2)
  have h2 := four_pi_mul_area_le h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1 h2
  have h3 : planeArea (convexHull ℝ (X : Set R2d)) ≤ (X.card : ℝ) ^ 2 / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith
theorem card_split : n ≤ (A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card + (core A).card + (freeOut A X).card := by
  have hsub : A ⊆ A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d)) ∪ core A ∪ freeOut A X := by
    intro x hx
    by_cases h1 : x ∈ convexHull ℝ (X : Set R2d)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h1⟩))
    · by_cases h2 : x ∈ core A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h2, h1⟩)
  have h1 := Finset.card_le_card hsub
  rw [h.lex.1.1.1] at h1
  exact h1.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
theorem card_edges_le : ((edgesT A).card : ℝ) ≤ 2 * Real.pi * R := by
  have h1 := sum_sides_le h.lex h.three_le
  rw [h.round.diam] at h1
  have h2 : ((edgesT A).card : ℝ) ≤ ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 := by
    rw [← ccwSides_diamPoints, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun p hp => ?_
    have hs := mem_ccwSides.1 hp
    exact lex_sep h.lex _ (Erdos99Lean.diamPoints_subset A hs.1) _ (Erdos99Lean.diamPoints_subset A hs.2.1) hs.2.2.1
  linarith
theorem card_cell_le : (X.card : ℝ) ≤ 2 * Real.pi * R := by
  have h1 := Erdos99Lean.cornerPerimeter_le_pi_mul_diam h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1
  have h2 : Metric.diam (X : Set R2d) ≤ Metric.diam (A : Set R2d) :=
    Metric.diam_mono (Finset.coe_subset.2 (h.cell.1.trans (Erdos99Lean.core_subset A))) A.finite_toSet.isBounded
  rw [h.round.diam] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  linarith
theorem card_edges_sub_le : ((edgesT A).card : ℝ) - X.card ≤ 2 * Real.pi * δ := by
  have hR := h.round.big
  have hsm := h.round.small
  have hδ := h.round.nonneg
  have hpi := Real.pi_pos
  have hr : 0 ≤ R - δ := by linarith
  have h1 := four_pi_mul_area_le h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set R2d)) ≠ ⊤ := ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have h2 : Real.pi * (R - δ) ^ 2 ≤ planeArea (convexHull ℝ (X : Set R2d)) := by
    have h3 := ENNReal.toReal_mono hfin (MeasureTheory.measure_mono (μ := MeasureTheory.volume) h.round.inner)
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] at h3
    rw [ENNReal.toReal_ofReal hpi.le, mul_comm] at h3
    exact h3
  have h3 : (2 * Real.pi * (R - δ)) ^ 2 ≤ (X.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.pi by positivity)
    calc (2 * Real.pi * (R - δ)) ^ 2 = 4 * Real.pi * (Real.pi * (R - δ) ^ 2) := by ring
      _ ≤ _ := this.trans h1
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 h3
  have h5 := h.card_edges_le
  linarith
theorem xi_le : R * (2 * Real.pi * R - X.card) / 2 ≤ 17 * R + (Erdos99.rhombi (core A)).card + 2025 * (smallW A X : ℝ) ^ 2 := by
  have hR := h.round.big
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have h1 := pi_diam_sq_le h.lex.1.1
  rw [h.round.diam] at h1
  have h2 := h.card_in_le
  have h3 := h.card_split
  have h4 := SecOne.card_core_le h.lex h.three_le
  have h3' : (n : ℝ) ≤ ((A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card : ℝ) + ((core A).card : ℝ) + ((freeOut A X).card : ℝ) := by
    exact_mod_cast h3
  have h4' : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by exact_mod_cast h4
  have h5 := h.card_free_le
  have h6 := h.card_edges_le
  have h7 := h.card_cell_le
  have h8 := iso_defect (R := R) (p := X.card) rfl (by linarith) (Nat.cast_nonneg _)
  have hs1 : √3 / 2 ≤ 1 := by
    have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hs2 : (√3)⁻¹ ≤ 3 / 5 := by
    have : (5 : ℝ) / 3 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    calc (√3)⁻¹ ≤ (5 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ = 3 / 5 := by norm_num
  set a : ℝ := ((A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card : ℝ)
  set f : ℝ := ((freeOut A X).card : ℝ)
  set v : ℝ := ((core A).card : ℝ)
  set r : ℝ := ((Erdos99.rhombi (core A)).card : ℝ)
  set q : ℝ := ((edgesT A).card : ℝ)
  set p : ℝ := (X.card : ℝ)
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have hp0 : 0 ≤ p := Nat.cast_nonneg _
  have e1 : (n : ℝ) * (√3 / 2) ≤ a * (√3 / 2) + v + f := by
    have h9 := mul_le_mul_of_nonneg_right h3' (show 0 ≤ √3 / 2 by positivity)
    have h10 := mul_le_mul_of_nonneg_left hs1 (add_nonneg hv0 hf0)
    linarith
  have e2 : (√3)⁻¹ * p ≤ 3 / 5 * p := mul_le_mul_of_nonneg_right hs2 hp0
  have e3 : 2 * Real.pi * R ≤ 63 / 10 * R := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e4 : Real.pi * (2 * R) ^ 2 / 4 = Real.pi * R ^ 2 := by ring
  rw [e4] at h1
  linarith
theorem smallW_eq : smallW A X = (edgesT A).card - X.card + 4 - 2 * (slack₁ A + slack₂ A) := by
  have h1 := h.smallW_add
  rw [sum_wt_exc h.lex, sum_wt_eq h.lex h.three_le] at h1
  linarith
theorem numAdded_le : (numAdded A : ℤ) ≤ smallW A X := by
  refine le_trans ?_ h.card_smallCells_le
  have hone : ∀ Q ∈ smallCells A X, (addedSides Q).card ≤ 1 := fun Q hQ => IsCell.card_added_le_one h.lex (isCell_of_small hQ)
  have hsub : (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1) ⊆ (smallCells A X).biUnion addedSides := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added (Erdos99Lean.mem_edgesT.1 h1) h2
    exact Finset.mem_biUnion.2 ⟨Q, hQ, mem_addedSides.2 ⟨hs, h2⟩⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ 1 hone)
  rw [mul_one] at h1
  exact_mod_cast h1
theorem side_le {a b : R2d} (hs : IsEdgeT A a b) : dist a b ≤ 1 ∨ dist a b ≤ 5 * smallW A X := by
  by_cases hd : dist a b = 1
  · exact Or.inl hd.le
  · right
    obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
    have h1 := side_le_card h.lex (isCell_of_small hQ) hsQ
    have h2 : (Q.card : ℤ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℤ) :=
      Finset.single_le_sum (f := fun Q : Finset R2d => (Q.card : ℤ)) (fun _ _ => Int.natCast_nonneg _) hQ
    have h3 := h.sum_card_small_le
    push_cast at h3
    have h4 : (Q.card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h2.trans h3
    linarith
theorem bounds (hR : 10 ^ 6 ≤ R) (hδ : 10 ^ 8 * δ ≤ R) :
    (smallW A X : ℝ) ≤ 74000 ∧ -4 ≤ ((edgesT A).card : ℝ) - X.card ∧ ((edgesT A).card : ℝ) - X.card ≤ 74000 ∧
      2 * Real.pi * R - X.card ≤ 74000 ∧ ((Erdos99.rhombi (core A)).card : ℝ) ≤ 36000 * R ∧ ((core A).card : ℝ) ≤ 36020 * R := by
  have hR0 : 0 < R := by linarith
  have hδ0 := h.round.nonneg
  have hpi2 := Real.pi_lt_d2
  have hpq : ((edgesT A).card : ℝ) - X.card ≤ R / 10 ^ 7 := by
    have h1 := h.card_edges_sub_le
    have h2 : 2 * Real.pi * δ ≤ 63 / 10 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
    linarith
  have hwq : (smallW A X : ℝ) ≤ (edgesT A).card - X.card + 4 := by exact_mod_cast h.smallW_le
  have hw0 : (0 : ℝ) ≤ smallW A X := by exact_mod_cast h.smallW_nonneg
  have hN : ((innerStrips A X).card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h.card_innerStrips_le
  have hN0 : (0 : ℝ) ≤ (innerStrips A X).card := Nat.cast_nonneg _
  have hq := h.card_edges_le
  have hxi := h.xi_le
  have hc' : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by
    exact_mod_cast SecOne.card_core_le h.lex h.three_le
  have hsq : √(δ * R) ≤ R / 10 ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := mul_le_mul_of_nonneg_right hδ hR0.le
    nlinarith
  have hτ : tanB R δ ≤ 21 / 10 ^ 5 * R + 1 / 2 := by
    unfold tanB
    linarith
  have hrh := h.card_rhombi_le (η := 1 / 400) (by norm_num) (by norm_num) (by linarith)
  rw [h.round.diam] at hrh
  set w : ℝ := (smallW A X : ℝ)
  set N : ℝ := ((innerStrips A X).card : ℝ)
  set q : ℝ := ((edgesT A).card : ℝ)
  set p : ℝ := (X.card : ℝ)
  set r : ℝ := ((Erdos99.rhombi (core A)).card : ℝ)
  set ξ := 2 * Real.pi * R - p with hξ
  have hB : 40 / 17 * (1 / 400 * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2 ≤ 8 / 1000 * R := by linarith
  have hNB : N * (40 / 17 * (1 / 400 * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2) ≤ 5 * w * (8 / 1000 * R) :=
    (mul_le_mul_of_nonneg_left hB hN0).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hNN : N ^ 2 ≤ 25 * w ^ 2 := by
    have := pow_le_pow_left₀ hN0 hN 2
    linarith
  have hww : w ^ 2 ≤ w * (R / 10 ^ 7 + 4) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hw0
  have hwR : w * (R / 10 ^ 7 + 4) ≤ w * (5 / 10 ^ 6 * R) := mul_le_mul_of_nonneg_left (by linarith) hw0
  have hr : r ≤ 32000 * R + 41 / 1000 * (w * R) := by linarith
  have hx1 : R * ξ / 2 ≤ 32017 * R + 6 / 100 * (w * R) := by linarith
  have hwξ : w ≤ ξ + 4 := by linarith
  have hx2 : R * (ξ / 2) ≤ R * (32017 + 6 / 100 * w) := by linarith
  have hx3 := le_of_mul_le_mul_left hx2 hR0
  have hw : w ≤ 74000 - 1000 := by linarith
  have hξ' : ξ ≤ 74000 := by linarith
  have hr' : r ≤ 36000 * R := by
    have := mul_le_mul_of_nonneg_right hw hR0.le
    linarith
  have hq' : q ≤ 63 / 10 * R := hq.trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le)
  exact ⟨by linarith, by linarith, by linarith, hξ', hr', by linarith⟩
end Ring
theorem ring_bound : ∃ κ₀ > (0 : ℝ), ∃ K₀ : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset R2d) (o : R2d) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ₀ * R →
    smallW A X ≤ K₀ ∧ ((edgesT A).card : ℤ) - X.card ≤ K₀ := by
  refine ⟨1 / 10 ^ 8, by norm_num, 74000, 10 ^ 6, fun n A X o R δ h hR hδ => ?_⟩
  obtain ⟨b1, -, b3, -⟩ := h.bounds hR (by linarith)
  exact ⟨by exact_mod_cast b1, by exact_mod_cast b3⟩
theorem exists_ring (M : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsLexMinimalOptimum n A → ∀ κ > 0, κ ≤ 1 / 10 ^ 8 → ∀ (o : R2d) (P : Finset ℂ),
    LargeCell κ A o P → Erdos99Lean.IsBareHoop A ∨ ∃ X, P = Erdos99.cVerts X ∧ M ≤ Metric.diam (A : Set R2d) ∧
      Ring n A X o (Metric.diam (A : Set R2d) / 2) (κ * (Metric.diam (A : Set R2d) / 2)) ∧ (smallW A X : ℝ) ≤ 74000 ∧
      -4 ≤ ((edgesT A).card : ℝ) - X.card ∧ ((edgesT A).card : ℝ) - X.card ≤ 74000 ∧
      Real.pi * Metric.diam (A : Set R2d) - X.card ≤ 74000 ∧
      ((Erdos99.rhombi (core A)).card : ℝ) ≤ 18000 * Metric.diam (A : Set R2d) ∧ ((core A).card : ℝ) ≤ 18010 * Metric.diam (A : Set R2d) := by
  obtain ⟨N, hN⟩ := exists_diam_ge (max M (2 * 10 ^ 6))
  refine ⟨N, fun n hn A hA κ hκ0 hκ o P hP => ?_⟩
  have hD := hN n hn A hA.1.1
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hP' : LargeCell (1 / 10000) A o P := hP.mono (hκ.trans (by norm_num))
  by_cases hz : ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P
  · exact Or.inl (isBareHoop_of_common hA (by linarith) hP' hz)
  right
  obtain ⟨X, hX, rfl, -⟩ := exists_cell_of_largeCell hA (by linarith) hP'
  set D := Metric.diam (A : Set R2d) with hDdef
  have hκD : 10 ^ 8 * (κ * (D / 2)) ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hκ (show 0 ≤ D / 2 by linarith)
    linarith
  have hκD0 : 0 ≤ κ * (D / 2) := by
    have : 0 ≤ D := by linarith
    positivity
  have hring : Ring n A X o (D / 2) (κ * (D / 2)) := by
    refine ⟨hA, hX, ⟨hκD0, by linarith, by linarith, by ring, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [← Erdos99Lean.toC_mem_convexHull_iff]
      apply hP.2.2.1
      rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
      have h1 := Metric.mem_closedBall.1 hx
      linarith
    · intro x hx
      have h1 := Metric.mem_closedBall.1 (hP.2.2.2.1 (Finset.mem_coe.2 hx))
      linarith
    · intro z hzX hzF
      exact hz ⟨z, hzF, by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hzX⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hring.bounds (by linarith) (by linarith)
  exact ⟨X, rfl, hD1, hring, b1, b2, b3, by linarith, by linarith, by linarith⟩
end E99Hoop.Close
end

section -- E99Hoop.Corner.Defs
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
noncomputable section
def thick (A X : Finset R2d) (θ : ℝ) : ℝ := supportFn (diamPoints A : Set R2d) (e θ) - supportFn (X : Set R2d) (e θ)
structure Walk (X : Finset R2d) (o : R2d) (R ε : ℝ) (v : ℕ → R2d) (φ : ℕ → ℝ) : Prop where
  side : ∀ i, IsSide X (v i) (v (i + 1))
  dir : ∀ i, v (i + 1) - v i = J (e (φ i))
  per_v : ∀ i, v (i + X.card) = v i
  per_φ : ∀ i, φ (i + X.card) = φ i + 2 * Real.pi
  surj : ∀ x ∈ X, ∃ i < X.card, v i = x
  inj : ∀ i < X.card, ∀ j < X.card, v i = v j → i = j
  mono : Monotone φ
  lin : ∀ i j, i ≤ j → j ≤ i + 2 * X.card → |φ j - φ i - ((j : ℝ) - i) / R| ≤ ε
  pos : ∀ i, ‖v i - o - R • e (φ i)‖ ≤ ε * R
  start : 0 ≤ φ 0 ∧ φ 0 < 2 * Real.pi
structure ArcData (H : ℝ → ℝ) (φ : ℕ → ℝ) (K M : ℕ) (m : ℤ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ) (ε : ℝ) : Prop where
  cont : Continuous H
  per : Function.Periodic H (2 * Real.pi)
  M_le : M ≤ K
  M_le' : (M : ℤ) ≤ 2 * m + 7
  m_le : m ≤ K
  m_le_int : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ
  α_abs : ∀ j, |α j| ≤ 20
  lo : ∀ j, α j - Real.pi / 6 ≤ a j
  hi : ∀ j, b j ≤ α j + Real.pi / 6
  a_le_b : ∀ j, a j ≤ b j
  eq : ∀ i, (C i).Nonempty → H (φ i) = ∑ j ∈ C i, Real.cos (φ i - α j)
  near : ∀ θ, ∃ i, (C i).Nonempty ∧ ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε ∧ |H θ - H (φ i)| ≤ ε
  mem_arc : ∀ i, ∀ j ∈ C i, ∃ k : ℤ, a j ≤ φ i + k * (2 * Real.pi) ∧ φ i + k * (2 * Real.pi) ≤ b j
  arc_mem : ∀ i, (C i).Nonempty → ∀ j, ∀ k : ℤ, a j + ε ≤ φ i + k * (2 * Real.pi) → φ i + k * (2 * Real.pi) ≤ b j - ε → j ∈ C i
structure LimitData (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) : Prop where
  fin : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite
  Zper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z
  ab : ∀ j, a j < b j
  lo : ∀ j, α j - Real.pi / 6 ≤ a j
  hi : ∀ j, b j ≤ α j + Real.pi / 6
  ends : ∀ j, a j ∈ Z ∧ b j ∈ Z
  cont : Continuous H
  per : Function.Periodic H (2 * Real.pi)
  mem : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j
  ne : ∀ θ ∉ Z, (S θ).Nonempty
  eq : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)
  N_le : (N : ℤ) ≤ 2 * m + 7
  m_le : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ
structure Member (A X : Finset R2d) (o : R2d) (R ε : ℝ) (K : ℕ) (v : ℕ → R2d) (φ : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  walk : Walk X o R ε v φ
  conv : InConvexPosition X
  sub : X ⊆ A
  sep : Sep (A : Set R2d)
  diam : Metric.diam (A : Set R2d) = 2 * R
  r_le : ∀ i, r i ≤ K
  few : ((Finset.range X.card).filter (fun i => r i = 0)).card ≤ K
  count : (A.filter (fun x => x ∉ convexHull ℝ (X : Set R2d))).card ≤ ∑ i ∈ Finset.range X.card, r i + K
def IsConn (A X : Finset R2d) (p : R2d × R2d) : Prop :=
  IsStrip (core A) p ∧ IsSide X p.2 p.1 ∧ IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1
def PosCross (A X : Finset R2d) (p q : R2d × R2d) : Prop :=
  IsConn A X p ∧ q ∈ innerStrips A X ∧ ∃ k < hopLen (core A) p, ∃ l < hopLen (core A) q,
    rhombAt (core A) p k = rhombAt (core A) q l ∧ mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1
def posStrips (A X : Finset R2d) : Finset (R2d × R2d) := (innerStrips A X).filter (fun q => ∃ p, PosCross A X p q)
def crossSet (A X : Finset R2d) (p : R2d × R2d) : Finset (R2d × R2d) := (innerStrips A X).filter (fun q => PosCross A X p q)
end
end E99Hoop.Corner
end

section -- E99Hoop.LargeCell.BaseSat
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem rimRound_centre {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {κ κ₁ : ℝ} (h0 : 0 < κ₁) (h1 : κ₁ ≤ 1 / 200) (h9 : 9 * κ₁ ≤ κ)
    (hD : 750 ≤ κ₁ ^ 4 * Metric.diam (A : Set R2d)) : RimRound A (hullCentre A) κ κ₁ := by
  obtain ⟨a, b, -, d⟩ := round_of_optimal h.isMinimalOptimum.isOptimal h0 h1 hD
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have h2 : κ₁ * Metric.diam (A : Set R2d) ≤ κ * Metric.diam (A : Set R2d) := mul_le_mul_of_nonneg_right (by linarith) hD0
  refine ⟨fun v hv => ⟨by linarith [(b v hv).1], by linarith [(b v hv).2]⟩, fun x hx => ?_, fun v w hs hd x hx => (d v w hs hd x hx).trans h9⟩
  have hsub : convexHull ℝ (Erdos99.hullVertices A : Set R2d) ⊆ Metric.closedBall (hullCentre A) ((1 / 2 + κ) * Metric.diam (A : Set R2d)) := by
    refine convexHull_min (fun v hv => ?_) (convex_closedBall _ _)
    have := a.outer v (Finset.mem_coe.1 hv)
    rw [Metric.mem_closedBall]
    linarith
  have hx' : x ∈ convexHull ℝ (Erdos99.hullVertices A : Set R2d) := by
    rw [Erdos99.convexHull_hullVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  exact Metric.mem_closedBall.1 (hsub hx')
theorem exists_rimRound_centre {κ : ℝ} (hκ0 : 0 < κ) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsLexMinimalOptimum n A → RimRound A (hullCentre A) κ c := by
  have hκ : 0 < min (κ / 9) (1 / 200) := lt_min (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := exists_diam_ge (750 / (min (κ / 9) (1 / 200)) ^ 4)
  refine ⟨_, hκ, N, fun n hn A h => rimRound_centre h hκ (min_le_right _ _) ?_ ?_⟩
  · linarith [min_le_left (κ / 9) (1 / 200 : ℝ)]
  · have h1 := hN n hn A h.isMinimalOptimum.isOptimal
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
theorem saturation_centre {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Δ : Finset ℝ, ∃ κ > 0, ∃ c > 0, (∀ δ ∈ Δ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ c ≤ δ / 100) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsLexMinimalOptimum n A → RimRound A (hullCentre A) κ c ∧
        ∃ δ ∈ Δ, ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
          ∑ j ∈ Finset.range (rimM δ), |rimF A (hullCentre A) (Metric.diam (A : Set R2d) / 2) δ j -
            rimW A (hullCentre A) (Metric.diam (A : Set R2d) / 2) δ j| ≤ ε * Metric.diam (A : Set R2d) ∧
          innerW A (hullCentre A) (Metric.diam (A : Set R2d) / 2) δ ≤ ε * Metric.diam (A : Set R2d) ∧
          ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A (hullCentre A) (Metric.diam (A : Set R2d) / 2) δ j| ≤ ε * Metric.diam (A : Set R2d) := by
  set a := ladder ε with ha
  have ha0 : ∀ i, 0 < a i := ladder_pos hε
  have ha1 : ∀ i, a i ≤ 1 := ladder_le_one ε
  have hanti : Antitone a := ladder_antitone ε
  set d : ℕ → ℝ := fun i => scaleOf ε (a i) with hd
  have hd0 : ∀ i, 0 < d i := fun i => scaleOf_pos hε (ha0 i)
  have hd1 : ∀ i, d i ≤ ε / 1000 := by
    intro i
    show ε * a i / 40000000 ≤ ε / 1000
    have := mul_le_mul_of_nonneg_left (ha1 i) hε.le
    linarith
  have hdanti : Antitone d := by
    intro i j hij
    show ε * a j / 40000000 ≤ ε * a i / 40000000
    have := mul_le_mul_of_nonneg_left (hanti hij) hε.le
    linarith
  set J : ℕ := ⌈641 / ε⌉₊ with hJ
  have hJ' : (10 : ℝ) < J * (ε / 64) := by
    have h1 : 641 / ε ≤ J := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    linarith
  set L : ℕ := ⌈202 / ε⌉₊ + 5 with hL
  have hL4 : 4 < L := by omega
  have hL' : 202 / ε ≤ (L : ℝ) - 4 := by
    have h1 : 202 / ε ≤ (⌈202 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) = (⌈202 / ε⌉₊ : ℝ) + 5 := by rw [hL]; push_cast; ring
    linarith
  obtain ⟨c₀, hc₀, N₁, hN₁⟩ := exists_rimRound_centre (κ := d J / 100) (by have := hd0 J; positivity)
  set c := min c₀ (d J / 100) with hcdef
  have hc : 0 < c := lt_min hc₀ (by have := hd0 J; positivity)
  have hdJ : ∀ i < J, d J ≤ d i := fun i hi => hdanti hi.le
  set Kc : ℝ := ∑ i ∈ Finset.range J, constErr (d i) c (a i) L with hKc
  have hconst : ∀ i, 0 ≤ constErr (d i) c (a i) L := by
    intro i
    have h1 := hd0 i
    have h2 := ha0 i
    have h3 := (tentLip_pos h1).le
    have h4 := Real.pi_pos
    unfold constErr
    positivity
  obtain ⟨N₂, hN₂⟩ := exists_diam_ge (8 * Kc / ε + 1)
  refine ⟨(Finset.range J).image d, d J / 100, by have := hd0 J; positivity, c, hc, ?_, max 3 (max N₁ N₂), fun n hn A h => ?_⟩
  · intro δ hδ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hδ
    have := hdJ i (Finset.mem_range.1 hi)
    exact ⟨hd0 i, hd1 i, by linarith, (min_le_right _ _).trans (by linarith)⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hr := (hN₁ n hn1 A h).mono (min_le_left c₀ (d J / 100))
  have hDbig := hN₂ n hn2 A h.isMinimalOptimum.isOptimal
  set D := Metric.diam (A : Set R2d) with hD
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun i _ => hconst i
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDbig
  have hKD : Kc ≤ ε / 8 * D := by
    have h1 : 8 * Kc / ε ≤ D := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hq : ((edgesT A).card : ℝ) ≤ Real.pi * D := h.card_edgesT_le_pi_mul_diam
  have ht : ((Erdos99.tracks (core A)).card : ℝ) ≤ 3 * (edgesT A).card := by exact_mod_cast card_tracks_le h hn3
  obtain ⟨i, hi, hmid⟩ := Erdos99.exists_sparse_shell (Erdos99.tracks (core A)) (fun T => (Erdos99.trackLength (core A) T : ℝ)) hanti hD0
    (Cs := 10) (by have := Real.pi_lt_d2; nlinarith) hJ'
  have hκi : d J / 100 ≤ d i / 100 := by have := hdJ i hi; linarith
  obtain ⟨Bad, hBad, hBc, err, herr, r1, r2, r3⟩ := sat_step h hn3 (hd0 i) (by have := hd1 i; linarith) hκi hc
    ((min_le_right _ _).trans hκi) hr hD0 (ha0 (i + 1)) (hanti (Nat.le_succ i)) hL4
  have hM0 : (0 : ℝ) < rimM (d i) := by exact_mod_cast rimM_pos (hd0 i)
  have hbig : constErr (d i) c (a i) L ≤ ε / 8 * D :=
    (Finset.single_le_sum (fun i _ => hconst i) (Finset.mem_range.2 hi)).trans hKD
  have hfin := err_le (δ := d i) (c := c) (c₂ := a i) (c₁ := a (i + 1)) (M := rimM (d i)) (K := tentLip (d i)) (L := L)
    (t := (Erdos99.tracks (core A)).card) hε hD0 (Nat.cast_nonneg _) hq ht hmid (Nat.cast_nonneg Bad.card) hBc (ha0 i) rfl hc hM0
    (tentLip_pos (hd0 i)) (ladder_succ_le ε i) hL' hbig
  have herr' := herr.trans hfin
  have hεD := mul_pos hε hD0
  refine ⟨hr, d i, Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), Bad, hBad, ?_, by linarith, by linarith, by linarith⟩
  have h1 : (Bad.card : ℝ) * a i ≤ 200000 := by
    have : (Bad.card : ℝ) * a i * D ≤ 200000 * D := by
      have := Real.pi_lt_d2
      nlinarith
    exact le_of_mul_le_mul_right this hD0
  calc (Bad.card : ℝ) * d i = (Bad.card * a i) * (ε / 40000000) := by show (Bad.card : ℝ) * (ε * a i / 40000000) = _; ring
    _ ≤ 200000 * (ε / 40000000) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε := by linarith
variable (S : LexSeq)
namespace LexSeq
theorem ev_n (N : ℕ) : ∀ᶠ k in U, N ≤ S.n k := eventually_U (S.tend.eventually_ge_atTop N)
theorem round {κ : ℝ} (hκ : 0 < κ) : ∃ c > 0, ∀ᶠ k in U, RimRound (S.A k) (S.o k) κ c := by
  obtain ⟨c, hc, N, hN⟩ := exists_rimRound_centre hκ
  refine ⟨c, hc, ?_⟩
  filter_upwards [S.ev_n N] with k hk
  exact hN _ hk _ (S.lex k)
theorem round_raw {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) : ∀ᶠ k in U, 750 ≤ κ ^ 4 * Metric.diam (S.A k : Set R2d) := by
  filter_upwards [S.R_ge (750 / κ ^ 4)] with k hk
  have hR := S.R_pos k
  rw [div_le_iff₀ (by positivity)] at hk
  have h2 : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  have h3 : 0 < κ ^ 4 := by positivity
  rw [h2]
  nlinarith
theorem nearRound {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) :
    ∀ᶠ k in U, NearRound (Erdos99.hullVertices (S.A k)) (S.o k) (S.R k) (κ * S.R k) := by
  filter_upwards [S.round_raw (half_pos hκ) (by linarith)] with k hk
  have h := (round_of_optimal (S.lex k).isMinimalOptimum.isOptimal (half_pos hκ) (by linarith) hk).1
  have e : κ / 2 * Metric.diam (S.A k : Set R2d) = κ * S.R k := by
    unfold R D
    ring
  rw [e] at h
  exact h
theorem partner {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ v ∈ S.A k, ∀ w ∈ S.A k, dist v w = S.D k →
    ‖(v - S.o k) + (w - S.o k)‖ ≤ κ * S.R k := by
  have h0 : 0 < min (κ / 2) (1 / 200) := lt_min (by positivity) (by norm_num)
  filter_upwards [S.round_raw h0 (min_le_right _ _)] with k hk v hv w hw hvw
  have h := (round_of_optimal (S.lex k).isMinimalOptimum.isOptimal h0 (min_le_right _ _) hk).2.2.1 v hv w hw hvw
  have h2 : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  have hR := S.R_pos k
  rw [h2] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right (min_le_left (κ / 2) (1 / 200 : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * S.R k)
  linarith
theorem corner {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ v ∈ diamPoints (S.A k),
    (1 - κ) * S.R k ≤ dist v (S.o k) ∧ dist v (S.o k) ≤ (1 + κ) * S.R k := by
  obtain ⟨c, -, h⟩ := S.round (half_pos hκ)
  filter_upwards [h] with k hk v hv
  have h1 := hk.corner v hv
  have h2 : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  rw [h2] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
theorem ball {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ x ∈ S.A k, dist x (S.o k) ≤ (1 + κ) * S.R k := by
  obtain ⟨c, -, h⟩ := S.round (half_pos hκ)
  filter_upwards [h] with k hk x hx
  have h1 := hk.ball x hx
  have h2 : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  rw [h2] at h1
  linarith
theorem pl_le {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ p : R2d × R2d, p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ 1 + κ := by
  filter_upwards [S.ball hκ] with k hk p h1 h2
  have hR := S.R_pos k
  have h3 := hk _ (Finset.filter_subset _ _ h1)
  have h4 := hk _ (Finset.filter_subset _ _ h2)
  have h5 := dist_midpt_centre_le p (S.o k)
  show ‖place (S.o k) (S.R k) p‖ ≤ _
  rw [norm_place hR, div_le_iff₀ hR]
  linarith
theorem pl_st_le {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ k in U, ∀ p ∈ S.st k, ‖S.pl k p‖ ≤ 1 + κ ∧ ‖S.pl k (S.fin k p)‖ ≤ 1 + κ := by
  filter_upwards [S.pl_le hκ] with k hk p hp
  have h1 := Finset.mem_product.1 (S.mem_st.1 hp).mem
  have h2 := hopEnd_mem_core (S.mem_st.1 hp)
  exact ⟨hk p h1.1 h1.2, hk _ h2.1 h2.2⟩
theorem sat {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ δ κ c : ℝ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ 0 < c ∧ c ≤ δ / 100 ∧
    TentFacts δ ∧ ∀ᶠ k in U, RimRound (S.A k) (S.o k) κ c ∧ ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k ∧
      innerW (S.A k) (S.o k) (S.R k) δ ≤ ε * S.R k ∧
      ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k := by
  obtain ⟨Δ, κ, -, c, hc, hΔ, N, hN⟩ := saturation_centre (half_pos hε) (by linarith)
  have h1 : ∀ᶠ k in U, ∃ δ ∈ Δ, RimRound (S.A k) (S.o k) κ c ∧ ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
      ∑ j ∈ Finset.range (rimM δ), |rimF (S.A k) (S.o k) (S.R k) δ j - rimW (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k ∧
      innerW (S.A k) (S.o k) (S.R k) δ ≤ ε * S.R k ∧
      ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε * S.R k := by
    filter_upwards [S.ev_n N] with k hk
    obtain ⟨hr, δ, hδ, Bad, hB, h1, h2, h3, h4⟩ := hN _ hk _ (S.lex k)
    have e : ε / 2 * Metric.diam (S.A k : Set R2d) = ε * S.R k := by
      unfold R D
      ring
    rw [e] at h2 h3 h4
    exact ⟨δ, hδ, hr, Bad, hB, by linarith, h2, h3, h4⟩
  obtain ⟨δ, hδ, h2⟩ := eventually_exists_mem_U Δ h1
  obtain ⟨a1, a2, a3, a4⟩ := hΔ δ hδ
  exact ⟨δ, κ, c, a1, by linarith, a3, hc, a4, tentFacts a1 (by linarith), h2⟩
end LexSeq
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.CrossLoc
open scoped EuclideanGeometry
open scoped Classical
open Set
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
theorem ph_axis_num {η k m x y N : ℝ} (hη : 0 < η) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2 - η) (hm : 0 < m) (hkm : k ^ 2 + m ^ 2 = 1)
    (hN : 0 < N) (hN2 : N ^ 2 = 2 * (1 + k)) (hx : |x| < 1 / 2) (hy : √3 / 2 < y) :
    N / 5 ≤ y * (1 + k) - m * x ∧ η / 4 * N ≤ (1 + k) * x + m * y := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have h3a : 1.73 < √3 := by nlinarith
  have h3b : √3 < 1.74 := by nlinarith
  have hm1 : m ≤ 1 := by nlinarith
  have hNle : N ≤ 1.42 * (1 + k) := by
    by_contra hno
    push Not at hno
    have : (1.42 * (1 + k)) ^ 2 < N ^ 2 := by gcongr
    nlinarith
  constructor
  · have h1 : √3 / 2 * (1 + k) ≤ y * (1 + k) := mul_le_mul_of_nonneg_right hy.le (by linarith)
    have h2 : m * x ≤ 1 * (1 / 2) := by nlinarith
    nlinarith
  · have h1 : m * (√3 / 2) ≤ m * y := mul_le_mul_of_nonneg_left hy.le hm.le
    have h2 : -((1 + k) * (1 / 2)) ≤ (1 + k) * x := by nlinarith
    have h4 : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) = (1 + k) * (2 - 4 * k) := by
      have : (√3 * m) ^ 2 = 3 * (1 - k ^ 2) := by rw [mul_pow, h3]; linarith
      nlinarith
    have h5 : (1 + k) * (4 * η) ≤ (1 + k) * (2 - 4 * k) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : √3 * m + (1 + k) ≤ 3.3 := by nlinarith
    have h7 : 0 < √3 * m + (1 + k) := by positivity
    have h8 : 0 < √3 * m - (1 + k) := by
      by_contra hno
      push Not at hno
      have : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hno h7.le
      have : 0 < (1 + k) * (4 * η) := by positivity
      linarith
    have h9 : (1 + k) * (4 * η) ≤ (√3 * m - (1 + k)) * 3.3 := by
      have : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) ≤ (√3 * m - (1 + k)) * 3.3 := mul_le_mul_of_nonneg_left h6 h8.le
      linarith
    have h10 : η / 4 * N ≤ η / 4 * (1.42 * (1 + k)) := mul_le_mul_of_nonneg_left hNle (by linarith)
    have h11 : 0 < η * (1 + k) := by positivity
    nlinarith
theorem ph_axis {u₁ u₂ : R2d} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) {η : ℝ} (hη : 0 < η) (hk0 : 0 ≤ inner ℝ u₁ u₂)
    (hk1 : inner ℝ u₁ u₂ ≤ 1 / 2 - η) (hm : 0 < cross u₁ u₂) :
    ∃ c : R2d, ‖c‖ = 1 ∧
      (∀ w, ‖w‖ = 1 → |inner ℝ u₁ w| < 1 / 2 → √3 / 2 < cross u₁ w →
        1 / 5 ≤ inner ℝ c w ∧ cross c w ≤ -(η / 4 * inner ℝ c w)) ∧
      (∀ w, ‖w‖ = 1 → |inner ℝ u₂ w| < 1 / 2 → √3 / 2 < cross u₂ w →
        1 / 5 ≤ inner ℝ c w ∧ η / 4 * inner ℝ c w ≤ cross c w) := by
  have e1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by rw [← norm_sq_eq, h1]; norm_num
  have e2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by rw [← norm_sq_eq, h2]; norm_num
  have hkm : (inner ℝ u₁ u₂ : ℝ) ^ 2 + cross u₁ u₂ ^ 2 = 1 := by
    rw [inner_eq]
    unfold cross
    linear_combination (u₂ 0 ^ 2 + u₂ 1 ^ 2) * e1 + e2
  set k : ℝ := inner ℝ u₁ u₂ with hk
  set m : ℝ := cross u₁ u₂ with hmdef
  have hN2 : ‖J (u₁ + u₂)‖ ^ 2 = 2 * (1 + k) := by
    rw [norm_J, norm_sq_eq, hk, inner_eq]
    simp only [PiLp.add_apply]
    linear_combination e1 + e2
  have hN : 0 < ‖J (u₁ + u₂)‖ := by
    rcases (norm_nonneg (J (u₁ + u₂))).lt_or_eq with h | h
    · exact h
    · rw [← h] at hN2
      nlinarith
  set N := ‖J (u₁ + u₂)‖ with hNdef
  have hcn : ‖N⁻¹ • J (u₁ + u₂)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, ← hNdef, inv_mul_cancel₀ hN.ne']
  have hle : ∀ w : R2d, ‖w‖ = 1 → inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ 1 := by
    intro w hw
    have := real_inner_le_norm (N⁻¹ • J (u₁ + u₂)) w
    rwa [hcn, hw, one_mul] at this
  have hin : ∀ w : R2d, inner ℝ (N⁻¹ • J (u₁ + u₂)) w = (cross u₁ w + cross u₂ w) / N := by
    intro w
    rw [real_inner_smul_left, inner_J_left, cross_add_left]
    ring
  have hcr : ∀ w : R2d, cross (N⁻¹ • J (u₁ + u₂)) w = -((inner ℝ u₁ w + inner ℝ u₂ w) / N) := by
    intro w
    rw [cross_smul_left, ← inner_J_left, J_J, inner_neg_left, inner_add_left]
    ring
  refine ⟨N⁻¹ • J (u₁ + u₂), hcn, fun w hw hx hy => ?_, fun w hw hx hy => ?_⟩
  · obtain ⟨a1, a2⟩ := ph_axis_num hη hk0 hk1 hm hkm hN hN2 hx hy
    have f1 : cross u₂ w = k * cross u₁ w - m * inner ℝ u₁ w := by
      rw [hk, hmdef, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₂ 0 * w 1 - u₂ 1 * w 0) * e1
    have f2 : inner ℝ u₂ w = k * inner ℝ u₁ w + m * cross u₁ w := by
      rw [hk, hmdef, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₂ 0 * w 0 + u₂ 1 * w 1) * e1
    constructor
    · rw [hin, f1, le_div_iff₀ hN]
      linarith
    · have b1 : η / 4 ≤ (inner ℝ u₁ w + inner ℝ u₂ w) / N := by
        rw [f2, le_div_iff₀ hN]
        linarith
      have b2 : η / 4 * inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ η / 4 * 1 := mul_le_mul_of_nonneg_left (hle w hw) (by linarith)
      rw [hcr]
      linarith
  · have hx' : |-(inner ℝ u₂ w : ℝ)| < 1 / 2 := by rwa [abs_neg]
    obtain ⟨a1, a2⟩ := ph_axis_num hη hk0 hk1 hm hkm hN hN2 hx' hy
    have f1 : cross u₁ w = k * cross u₂ w + m * inner ℝ u₂ w := by
      rw [hk, hmdef, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₁ 0 * w 1 - u₁ 1 * w 0) * e2
    have f2 : inner ℝ u₁ w = k * inner ℝ u₂ w - m * cross u₂ w := by
      rw [hk, hmdef, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₁ 0 * w 0 + u₁ 1 * w 1) * e2
    constructor
    · rw [hin, f1, le_div_iff₀ hN]
      linarith
    · have b1 : (inner ℝ u₁ w + inner ℝ u₂ w) / N ≤ -(η / 4) := by
        rw [f2, div_le_iff₀ hN]
        linarith
      have b2 : η / 4 * inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ η / 4 * 1 := mul_le_mul_of_nonneg_left (hle w hw) (by linarith)
      rw [hcr]
      linarith
theorem ph_steps (z : ℕ → R2d) (c : R2d) {a : ℝ} {L : ℕ} (h : ∀ k < L, a ≤ inner ℝ c (z (k + 1) - z k)) (i n : ℕ) (hin : i + n ≤ L) :
    a * n ≤ inner ℝ c (z (i + n)) - inner ℝ c (z i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h (i + n) (by omega)
    rw [inner_sub_right] at h2
    push_cast
    rw [← add_assoc]
    linarith
section
variable {X : Finset R2d} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri
theorem ph_cross_aux {p q : R2d × R2d} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η) (hk0 : 0 ≤ inner ℝ (edir p) (edir q))
    (hk1 : inner ℝ (edir p) (edir q) ≤ 1 / 2 - η) (hm : 0 < cross (edir p) (edir q)) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  obtain ⟨c, hc, h1, h2⟩ := ph_axis (hp.norm_dir hX htri) (hq.norm_dir hX htri) hη hk0 hk1 hm
  have hη1 : η ≤ 1 / 2 := by linarith
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have sp : ∀ k < hopLen X p, _ := fun k hk => (let ⟨a, b, c⟩ := mids_step hX htri hk; h1 _ a b c)
  have sq : ∀ k < hopLen X q, _ := fun k hk => (let ⟨a, b, c⟩ := mids_step hX htri hk; h2 _ a b c)
  have ef : ∀ (σ a : ℝ) (v : R2d), inner ℝ (σ • J c + a • c) v = σ * cross c v + a * inner ℝ c v := by
    intro σ a v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_J_left]
  have tp := strictMonoOn_midline c (dart X p) (hopLen X p) (fun k hk => lt_of_lt_of_le (by norm_num) (sp k hk).1)
  have tq := strictMonoOn_midline c (dart X q) (hopLen X q) (fun k hk => lt_of_lt_of_le (by norm_num) (sq k hk).1)
  have gp := strictMonoOn_midline ((-1 : ℝ) • J c + (-(η / 8)) • c) (dart X p) (hopLen X p) (fun k hk => by
    obtain ⟨a1, a2⟩ := sp k hk
    rw [ef]
    unfold mids at a1 a2
    nlinarith)
  have gq := strictMonoOn_midline ((1 : ℝ) • J c + (-(η / 8)) • c) (dart X q) (hopLen X q) (fun k hk => by
    obtain ⟨a1, a2⟩ := sq k hk
    rw [ef]
    unfold mids at a1 a2
    nlinarith)
  simp only [ef] at gp gq
  have mp : ∀ k : ℕ, midline (dart X p) (k : ℝ) = mids X p k := fun k => curve_natCast _ k
  have mq : ∀ k : ℕ, midline (dart X q) (k : ℝ) = mids X q k := fun k => curve_natCast _ k
  obtain ⟨a, rfl⟩ : ∃ a, i = a + N := ⟨i - N, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 7 * N := ⟨j - 7 * N, by omega⟩
  have ip : ∀ k : ℕ, k ≤ hopLen X p → (k : ℝ) ∈ Icc (0 : ℝ) (hopLen X p) := fun k hk => ⟨k.cast_nonneg, Nat.cast_le.2 hk⟩
  have iq : ∀ k : ℕ, k ≤ hopLen X q → (k : ℝ) ∈ Icc (0 : ℝ) (hopLen X q) := fun k hk => ⟨k.cast_nonneg, Nat.cast_le.2 hk⟩
  have P1 := ph_steps (mids X p) c (fun k hk => (sp k hk).1) a N (by omega)
  have P2 := ph_steps (mids X p) c (fun k hk => (sp k hk).1) (a + N) N (by omega)
  have Q1 := ph_steps (mids X q) c (fun k hk => (sq k hk).1) b (7 * N) (by omega)
  have Q2 := ph_steps (mids X q) c (fun k hk => (sq k hk).1) (b + 7 * N) (7 * N) (by omega)
  have up : ∀ k < hopLen X p, -1 ≤ inner ℝ (-c) (mids X p (k + 1) - mids X p k) := by
    intro k hk
    have h3 := real_inner_le_norm c (mids X p (k + 1) - mids X p k)
    rw [hc, (mids_step hX htri hk).1, one_mul] at h3
    rw [inner_neg_left]
    linarith
  have P3 := ph_steps (mids X p) (-c) up a N (by omega)
  have P4 := ph_steps (mids X p) (-c) up (a + N) N (by omega)
  rw [inner_neg_left, inner_neg_left] at P3 P4
  push_cast at Q1 Q2
  have d1 : |inner ℝ c (mids X p (a + N)) - inner ℝ c (mids X q (b + 7 * N))| ≤ d := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hc, one_mul]
  have d2 : |cross c (mids X p (a + N)) - cross c (mids X q (b + 7 * N))| ≤ d := by
    rw [← inner_J_left, ← inner_J_left, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_J, hc, one_mul]
  obtain ⟨d1a, d1b⟩ := abs_le.1 d1
  obtain ⟨d2a, d2b⟩ := abs_le.1 d2
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hηN : 0 < η * N := by positivity
  have hηN' : η * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hη1 (by linarith)
  have hηd : η * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hη1 hd0
  have ap : a ≤ hopLen X p := by omega
  have ap1 : a + N ≤ hopLen X p := by omega
  have ap2 : a + N + N ≤ hopLen X p := by omega
  have bq : b ≤ hopLen X q := by omega
  have bq1 : b + 7 * N ≤ hopLen X q := by omega
  have bq2 : b + 7 * N + 7 * N ≤ hopLen X q := by omega
  have hNpos : 0 < N := hN
  refine IsStrip.share_of_over hX htri hq (σ₀ := (a : ℕ)) (σ₁ := (a + N + N : ℕ)) (τ₀ := (b : ℕ)) (τ₁ := (b + 7 * N + 7 * N : ℕ))
    a.cast_nonneg (Nat.cast_le.2 (by omega)) (Nat.cast_le.2 ap2) b.cast_nonneg (Nat.cast_le.2 (by omega)) (Nat.cast_le.2 bq2) hc
    (tq.mono (Icc_subset_Icc b.cast_nonneg (Nat.cast_le.2 bq2))) ?_ ?_ ?_
  · intro σ hσ
    have hσ' : σ ∈ Icc (0 : ℝ) (hopLen X p) := ⟨a.cast_nonneg.trans hσ.1, hσ.2.trans (Nat.cast_le.2 ap2)⟩
    have h3 := tp.monotoneOn (ip a ap) hσ' hσ.1
    have h4 := tp.monotoneOn hσ' (ip _ ap2) hσ.2
    simp only [mp] at h3 h4
    rw [mq, mq]
    constructor
    · linarith
    · linarith
  · intro τ hτ he
    have hτ' : τ ∈ Icc (0 : ℝ) (hopLen X q) := ⟨b.cast_nonneg.trans hτ.1, hτ.2.trans (Nat.cast_le.2 bq2)⟩
    rw [mp] at he ⊢
    have h3 : τ < (b + 7 * N : ℕ) := by
      by_contra hno
      push Not at hno
      have := tq.monotoneOn (iq _ bq1) hτ' hno
      simp only [mq] at this
      linarith
    have h4 := gq hτ' (iq _ bq1) h3
    have h5 := gp (ip a ap) (ip _ ap1) (Nat.cast_lt.2 (by omega : a < a + N))
    simp only [mp, mq, he] at h4 h5
    nlinarith
  · intro τ hτ he
    have hτ' : τ ∈ Icc (0 : ℝ) (hopLen X q) := ⟨b.cast_nonneg.trans hτ.1, hτ.2.trans (Nat.cast_le.2 bq2)⟩
    rw [mp] at he ⊢
    have h3 : (b + 7 * N : ℕ) < τ := by
      by_contra hno
      push Not at hno
      have := tq.monotoneOn hτ' (iq _ bq1) hno
      simp only [mq] at this
      linarith
    have h4 := gq (iq _ bq1) hτ' h3
    have h5 := gp (ip _ ap1) (ip _ ap2) (Nat.cast_lt.2 (by omega : a + N < a + N + N))
    simp only [mp, mq, he] at h4 h5
    nlinarith
theorem phOn_of_rev {q : R2d × R2d} (hq : IsStrip X q) {Q : Finset R2d} (h : phOn X (revDart (hopEnd X q)) Q) : phOn X q Q := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [hq.hopLen_rev hX htri] at hk
  refine ⟨hopLen X q - (k + 1), by omega, ?_⟩
  rw [hq.dart_rev hX htri hk.le, hq.dart_rev hX htri hk, rhomb_rev, show hopLen X q - (k + 1) + 1 = hopLen X q - k by omega]
theorem ph_share_on {p q : R2d × R2d} (h : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q)) :
    ∃ Q, phOn X p Q ∧ phOn X q Q := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  exact ⟨_, ⟨k, hk, rfl⟩, ⟨l, hl, e⟩⟩
theorem ph_cross_pos {p q : R2d × R2d} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η)
    (hk0 : 0 ≤ inner ℝ (edir p) (edir q)) (hk1 : inner ℝ (edir p) (edir q) ≤ 1 / 2 - η) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ∃ Q, phOn X p Q ∧ phOn X q Q := by
  rcases lt_trichotomy (cross (edir p) (edir q)) 0 with h | h | h
  · obtain ⟨Q, h1, h2⟩ := ph_share_on hX htri (ph_cross_aux hX htri hq hp hη (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
      (by rw [cross_swap]; linarith) hN hj hj' hi hi' (by rwa [norm_sub_rev]) hdN)
    exact ⟨Q, h2, h1⟩
  · exfalso
    have h1 : ‖edir p‖ ^ 2 = 1 := by rw [show ‖edir p‖ = 1 from hp.norm_dir hX htri]; norm_num
    have h2 : ‖edir q‖ ^ 2 = 1 := by rw [show ‖edir q‖ = 1 from hq.norm_dir hX htri]; norm_num
    rw [norm_sq_eq] at h1 h2
    have h3 : (inner ℝ (edir p) (edir q) : ℝ) ^ 2 + cross (edir p) (edir q) ^ 2 = 1 := by
      rw [inner_eq]
      unfold cross
      linear_combination (edir q 0 ^ 2 + edir q 1 ^ 2) * h1 + h2
    rw [h] at h3
    nlinarith
  · exact ph_share_on hX htri (ph_cross_aux hX htri hp hq hη hk0 hk1 h hN hi hi' hj hj' hd hdN)
theorem ph_cross {p q : R2d × R2d} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η)
    (hk : |inner ℝ (edir p) (edir q)| ≤ 1 / 2 - η) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ∃ Q, phOn X p Q ∧ phOn X q Q := by
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  rcases le_total 0 (inner ℝ (edir p) (edir q) : ℝ) with h | h
  · exact ph_cross_pos hX htri hp hq hη h k2 hN hi hi' hj hj' hd hdN
  · have e : edir (revDart (hopEnd X q)) = -edir q := by rw [ph_edir_rev, edir_hopEnd]
    have hl := hq.hopLen_rev hX htri
    obtain ⟨Q, h1, h2⟩ := ph_cross_pos hX htri hp hq.rev hη (by rw [e, inner_neg_right]; linarith)
      (by rw [e, inner_neg_right]; linarith) hN hi hi' (j := hopLen X q - j) (by omega) (by rw [hl]; omega) (d := d)
      (by rw [hq.mids_rev hX htri (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]; exact hd) hdN
    exact ⟨Q, h1, phOn_of_rev hX htri hq h2⟩
end
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.PhaseDefs
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
variable (S : LexSeq)
namespace LexSeq
def rh (k : ℕ) : Finset (Finset R2d) := Erdos99.rhombi (core (S.A k))
def phIn (k : ℕ) (x : R2d) (δ : ℝ) (Q : Finset R2d) : Prop := ∀ v ∈ Q, ‖v - S.o k - S.R k • x‖ ≤ δ * S.R k
def phFar (k : ℕ) (p : ℂ) (η : ℝ) (Q : Finset R2d) : Prop := ∃ s ∈ S.st k, phOn (core (S.A k)) s Q ∧ η < ‖phDir s - p‖
def phNear (k : ℕ) (p : ℂ) (η : ℝ) (Q : Finset R2d) : Prop := ∃ s ∈ S.st k, phOn (core (S.A k)) s Q ∧ ‖phDir s - p‖ ≤ η
end LexSeq
theorem ph_area_bounds (k : ℕ) {Q : Finset R2d} (hQ : Q ∈ S.rh k) : √3 / 2 < rhombusArea Q ∧ rhombusArea Q ≤ 1 :=
  rhombusArea_bounds (lex_sep (S.lex k)) (S.lex k).1.2.1 hQ
theorem ph_exists_on_st (k : ℕ) {Q : Finset R2d} (hQ : Q ∈ S.rh k) : ∃ s ∈ S.st k, phOn (core (S.A k)) s Q := by
  obtain ⟨s, h1, h2⟩ := ph_exists_on (S.lex k) hQ
  exact ⟨s, mem_strips.2 h1, h2⟩
theorem ph_diam (k : ℕ) {Q : Finset R2d} (hQ : Q ∈ S.rh k) {v w : R2d} (hv : v ∈ Q) (hw : w ∈ Q) : ‖v - w‖ ≤ 2 := by
  obtain ⟨s, -, h2⟩ := ph_exists_on (S.lex k) hQ
  obtain ⟨t, -, -, -, h3, h4, a, e⟩ := phOn_other (lex_sepCore (S.lex k)) (lex_triCore (S.lex k)) h2
  have key : ∀ x ∈ Q, ‖x - (a + (1 / 2 : ℝ) • (edir s + edir t))‖ ≤ 1 := by
    intro x hx
    rw [e] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have n1 : ‖(1 / 2 : ℝ) • edir s‖ = 1 / 2 := by rw [norm_smul, h3]; norm_num
    have n2 : ‖(1 / 2 : ℝ) • edir t‖ = 1 / 2 := by rw [norm_smul, h4]; norm_num
    have n3 := norm_add_le ((1 / 2 : ℝ) • edir s) ((1 / 2 : ℝ) • edir t)
    have n4 := norm_sub_le ((1 / 2 : ℝ) • edir s) ((1 / 2 : ℝ) • edir t)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show x - (x + (1 / 2 : ℝ) • (edir s + edir t)) = -((1 / 2 : ℝ) • edir s + (1 / 2 : ℝ) • edir t) by module, norm_neg]
      linarith
    · rw [show a + edir s - (a + (1 / 2 : ℝ) • (edir s + edir t)) = (1 / 2 : ℝ) • edir s - (1 / 2 : ℝ) • edir t by module]
      linarith
    · rw [show a + edir t - (a + (1 / 2 : ℝ) • (edir s + edir t)) = -((1 / 2 : ℝ) • edir s - (1 / 2 : ℝ) • edir t) by module, norm_neg]
      linarith
    · rw [show a + edir s + edir t - (a + (1 / 2 : ℝ) • (edir s + edir t)) = (1 / 2 : ℝ) • edir s + (1 / 2 : ℝ) • edir t by module]
      linarith
  have h5 := norm_sub_le_norm_sub_add_norm_sub v (a + (1 / 2 : ℝ) • (edir s + edir t)) w
  have h6 := key v hv
  have h7 := key w hw
  rw [norm_sub_rev] at h7
  linarith
end
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.PhaseDir
open scoped EuclideanGeometry
open scoped Classical
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
theorem ph_toC (u : R2d) : Erdos99.toC u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply u
theorem ph_dir6 {u : R2d} (hu : ‖u‖ = 1) : Erdos99.dir6 u = Erdos99.toC u ^ 6 := by
  unfold Erdos99.dir6
  rw [hu]
  simp
theorem ph_toC_e (α : ℝ) : Erdos99.toC (e α) = Complex.exp (α * Complex.I) := by
  rw [ph_toC, Complex.exp_mul_I]
  simp
theorem ph_exists_angle {p : ℂ} (hp : ‖p‖ = 1) : ∃ ω : ℝ, Erdos99.dir6 (e ω) = p := by
  refine ⟨Complex.arg p / 6, ?_⟩
  rw [ph_dir6 (norm_e _), ph_toC_e, ← Complex.exp_nat_mul]
  have h := Complex.norm_mul_exp_arg_mul_I p
  rw [hp, Complex.ofReal_one, one_mul] at h
  nth_rewrite 2 [← h]
  congr 1
  push_cast
  ring
theorem ph_sixth {x y s : ℝ} (h1 : x ^ 2 + y ^ 2 = 1) (hx : 1 / 4 ≤ x ^ 2) (hs : s ^ 2 = 3 / 16)
    (hp : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 + 2 * s * (x * y))
    (hm : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 - 2 * s * (x * y)) : ((x : ℂ) + y * Complex.I) ^ 6 = 1 := by
  have a1 : (2 * s * (x * y)) ^ 2 ≤ (1 / 2 * y ^ 2) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  have a2 : 3 / 4 * (x ^ 2 * y ^ 2) ≤ 1 / 4 * (y ^ 2 * y ^ 2) := by
    have : (2 * s * (x * y)) ^ 2 = 4 * s ^ 2 * (x ^ 2 * y ^ 2) := by ring
    rw [this, hs] at a1
    nlinarith
  have a3 : y ^ 2 * (y ^ 2 - 3 * x ^ 2) = 0 := by
    have b1 : 0 ≤ y ^ 2 * (y ^ 2 - 3 * x ^ 2) := by nlinarith
    have b2 : y ^ 2 * (y ^ 2 - 3 * x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (by linarith)
    linarith
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases mul_eq_zero.1 a3 with h | h
  · have hy : y = 0 := by simpa using h
    subst hy
    have hx1 : x ^ 2 = 1 := by linarith
    have hx1' : (x : ℂ) ^ 2 = 1 := by exact_mod_cast hx1
    calc ((x : ℂ) + (0 : ℝ) * Complex.I) ^ 6 = ((x : ℂ) ^ 2) ^ 3 := by push_cast; ring
      _ = 1 := by rw [hx1']; norm_num
  · have hx1 : x ^ 2 = 1 / 4 := by linarith
    have hy1 : y ^ 2 = 3 / 4 := by linarith
    have hx1' : (x : ℂ) ^ 2 = 1 / 4 := by
      have : ((x ^ 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by rw [hx1]
      push_cast at this
      exact this
    have hy1' : (y : ℂ) ^ 2 = 3 / 4 := by
      have : ((y ^ 2 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by rw [hy1]
      push_cast at this
      exact this
    have e2 : ((x : ℂ) + y * Complex.I) ^ 2 = -1 / 2 + 2 * x * y * Complex.I := by
      linear_combination hx1' + (y : ℂ) ^ 2 * hI - hy1'
    have e3 : (2 * (x : ℂ) * y) ^ 2 = 3 / 4 := by
      rw [mul_pow, mul_pow, hx1', hy1']; norm_num
    have e4 : (-1 / 2 + 2 * (x : ℂ) * y * Complex.I) ^ 2 = -1 / 2 - 2 * x * y * Complex.I := by
      linear_combination (2 * (x : ℂ) * y) ^ 2 * hI - e3
    calc ((x : ℂ) + y * Complex.I) ^ 6 = (((x : ℂ) + y * Complex.I) ^ 2) ^ 2 * ((x : ℂ) + y * Complex.I) ^ 2 := by ring
      _ = 1 := by
        rw [e2, e4]
        linear_combination -(2 * (x : ℂ) * y) ^ 2 * hI + e3
theorem ph_quarter {t : ℝ} (h : 1 / 2 ≤ |t|) : 1 / 4 ≤ t ^ 2 := by
  rw [← sq_abs]
  nlinarith
theorem ph_split {u v : R2d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (inner ℝ u v : ℝ) ^ 2 + cross u v ^ 2 = 1 := by
  have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  have h2 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
  rw [norm_sq_eq] at h1 h2
  rw [inner_eq]
  unfold cross
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h1 + h2
theorem ph_dirs_exact {u w u' w' : R2d} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1)
    (h : |inner ℝ u w| = 1 / 2) (h' : |inner ℝ u' w'| = 1 / 2) (h1 : 1 / 2 ≤ |inner ℝ u u'|) (h2 : 1 / 2 ≤ |inner ℝ u w'|)
    (h3 : 1 / 2 ≤ |inner ℝ w u'|) (h4 : 1 / 2 ≤ |inner ℝ w w'|) : Erdos99.toC u ^ 6 = Erdos99.toC u' ^ 6 := by
  have e1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
  have e1' : u' 0 ^ 2 + u' 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu']; norm_num
  set x : ℝ := inner ℝ u u' with hx
  set y : ℝ := cross u u' with hy
  set a : ℝ := inner ℝ u w with ha
  set b : ℝ := cross u w with hb
  set a' : ℝ := inner ℝ u' w' with ha'
  set b' : ℝ := cross u' w' with hb'
  have hxy : x ^ 2 + y ^ 2 = 1 := ph_split hu hu'
  have hab : a ^ 2 + b ^ 2 = 1 := ph_split hu hw
  have hab' : a' ^ 2 + b' ^ 2 = 1 := ph_split hu' hw'
  have ha2 : a ^ 2 = 1 / 4 := by rw [← sq_abs, h]; norm_num
  have ha2' : a' ^ 2 = 1 / 4 := by rw [← sq_abs, h']; norm_num
  have hb2 : b ^ 2 = 3 / 4 := by linarith
  have hb2' : b' ^ 2 = 3 / 4 := by linarith
  have f3 : inner ℝ w u' = a * x + b * y := by
    rw [hx, hy, ha, hb, inner_eq, inner_eq, inner_eq]
    unfold cross
    linear_combination -(w 0 * u' 0 + w 1 * u' 1) * e1
  have f2 : inner ℝ u w' = a' * x - b' * y := by
    rw [hx, hy, ha', hb', inner_eq, inner_eq, inner_eq]
    unfold cross
    linear_combination -(u 0 * w' 0 + u 1 * w' 1) * e1'
  have f5 : cross u w' = a' * y + b' * x := by
    rw [hx, hy, ha', hb', inner_eq, inner_eq]
    unfold cross
    linear_combination -(u 0 * w' 1 - u 1 * w' 0) * e1'
  have f4 : inner ℝ w w' = (a * a' + b * b') * x + (b * a' - a * b') * y := by
    have : inner ℝ w w' = a * inner ℝ u w' + b * cross u w' := by
      rw [ha, hb, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(w 0 * w' 0 + w 1 * w' 1) * e1
    rw [this, f2, f5]
    ring
  have g1 := ph_quarter h1
  have g2 := ph_quarter h2
  have g3 := ph_quarter h3
  have g4 := ph_quarter h4
  rw [f2] at g2
  rw [f3] at g3
  rw [f4] at g4
  have q3 : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 + 2 * (a * b) * (x * y) := by
    have : (a * x + b * y) ^ 2 = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + 2 * (a * b) * (x * y) := by ring
    rw [this, ha2, hb2] at g3
    exact g3
  have q2 : 1 / 4 ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 - 2 * (a' * b') * (x * y) := by
    have : (a' * x - b' * y) ^ 2 = a' ^ 2 * x ^ 2 + b' ^ 2 * y ^ 2 - 2 * (a' * b') * (x * y) := by ring
    rw [this, ha2', hb2'] at g2
    exact g2
  have hs : (a * b) ^ 2 = 3 / 16 := by rw [mul_pow, ha2, hb2]; norm_num
  have hs' : (a' * b') ^ 2 = 3 / 16 := by rw [mul_pow, ha2', hb2']; norm_num
  have hsix : ((x : ℂ) + y * Complex.I) ^ 6 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans hs'.symm) with hc | hc
    · rw [← hc] at q2
      exact ph_sixth hxy g1 hs q3 q2
    · refine ph_sixth hxy g1 hs q3 ?_
      have hc' : a' * b' = -(a * b) := by rw [hc, neg_neg]
      have p1 : (a * a' + b * b') ^ 2 = 1 / 4 := by
        linear_combination a' ^ 2 * ha2 + 1 / 4 * ha2' + b' ^ 2 * hb2 + 3 / 4 * hb2' + 2 * (a * b) * hc' - 2 * hs
      have p2 : (b * a' - a * b') ^ 2 = 3 / 4 := by
        linear_combination a' ^ 2 * hb2 + 3 / 4 * ha2' + b' ^ 2 * ha2 + 1 / 4 * hb2' - 2 * (a * b) * hc' + 2 * hs
      have p3 : 2 * ((a * a' + b * b') * (b * a' - a * b')) = -(2 * (a * b)) := by
        linear_combination 2 * (a * b) * ha2' - 2 * (a * b) * hb2' + 2 * (a' * b') * hb2 - 2 * (a' * b') * ha2 + hc'
      have : ((a * a' + b * b') * x + (b * a' - a * b') * y) ^ 2 =
          (a * a' + b * b') ^ 2 * x ^ 2 + (b * a' - a * b') ^ 2 * y ^ 2 +
            2 * ((a * a' + b * b') * (b * a' - a * b')) * (x * y) := by ring
      rw [this, p1, p2, p3] at g4
      linarith
  have hz : Erdos99.toC u' = ((x : ℂ) + y * Complex.I) * Erdos99.toC u := by
    have r0 : u' 0 = x * u 0 - y * u 1 := by
      rw [hx, hy, inner_eq]
      unfold cross
      linear_combination -(u' 0) * e1
    have r1 : u' 1 = x * u 1 + y * u 0 := by
      rw [hx, hy, inner_eq]
      unfold cross
      linear_combination -(u' 1) * e1
    rw [ph_toC, ph_toC, r0, r1]
    push_cast
    linear_combination -((y : ℂ) * (u 1 : ℂ)) * Complex.I_sq
  rw [hz, mul_pow, hsix, one_mul]
theorem ph_dirs {κ : ℝ} (hκ : 0 < κ) : ∃ m > 0, ∀ u w u' w' : R2d, ‖u‖ = 1 → ‖w‖ = 1 → ‖u'‖ = 1 → ‖w'‖ = 1 →
    |inner ℝ u w| < 1 / 2 → 1 / 2 - m ≤ |inner ℝ u w| → |inner ℝ u' w'| < 1 / 2 → 1 / 2 - m ≤ |inner ℝ u' w'| →
    κ ≤ ‖Erdos99.dir6 u - Erdos99.dir6 u'‖ → ∃ a, (a = u ∨ a = w) ∧ ∃ b, (b = u' ∨ b = w') ∧ |inner ℝ a b| ≤ 1 / 2 - m := by
  let G : R2d × R2d × R2d × R2d → ℝ := fun t => max (max (|(|inner ℝ t.1 t.2.1| - 1 / 2)|) (|(|inner ℝ t.2.2.1 t.2.2.2| - 1 / 2)|))
    (1 / 2 - min (min |inner ℝ t.1 t.2.2.1| |inner ℝ t.1 t.2.2.2|) (min |inner ℝ t.2.1 t.2.2.1| |inner ℝ t.2.1 t.2.2.2|))
  let S1 : Set R2d := Metric.sphere 0 1
  let K : Set (R2d × R2d × R2d × R2d) := (S1 ×ˢ S1 ×ˢ S1 ×ˢ S1) ∩ {t | κ ≤ ‖Erdos99.toC t.1 ^ 6 - Erdos99.toC t.2.2.1 ^ 6‖}
  have hc : Continuous Erdos99.toC := Erdos99.toC.continuous
  have hK : IsCompact K := by
    refine IsCompact.inter_right ?_ ?_
    · exact (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _)))
    · refine isClosed_le continuous_const ?_
      fun_prop
  have hG : Continuous G := by
    fun_prop
  have hpos : ∀ t ∈ K, 0 < G t := by
    rintro ⟨u, w, u', w'⟩ ⟨⟨h1, h2, h3, h4⟩, h5⟩
    by_contra hno
    push Not at hno
    have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 h1
    have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    have h3 : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.1 h3
    have h4 : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.1 h4
    obtain ⟨g1, g2⟩ := max_le_iff.1 hno
    obtain ⟨g3, g4⟩ := max_le_iff.1 g1
    have g3' := sub_eq_zero.1 (abs_nonpos_iff.1 g3)
    have g4' := sub_eq_zero.1 (abs_nonpos_iff.1 g4)
    have g5 := sub_nonpos.1 g2
    simp only [le_min_iff] at g5
    have := ph_dirs_exact h1 h2 h3 h4 g3' g4' g5.1.1 g5.1.2 g5.2.1 g5.2.2
    have h5' : κ ≤ ‖Erdos99.toC u ^ 6 - Erdos99.toC u' ^ 6‖ := h5
    rw [this, sub_self, norm_zero] at h5'
    linarith
  obtain ⟨m, hm, hmG⟩ : ∃ m > 0, ∀ t ∈ K, m ≤ G t := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => by rw [h] at ht; exact absurd ht (Set.notMem_empty _)⟩
    · obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn h hG.continuousOn
      exact ⟨G t, hpos t ht, fun s hs => hmin hs⟩
  refine ⟨m / 2, by positivity, fun u w u' w' h1 h2 h3 h4 a1 a2 b1 b2 hd => ?_⟩
  have hmem : ((u, w, u', w') : R2d × R2d × R2d × R2d) ∈ K := by
    refine ⟨⟨mem_sphere_zero_iff_norm.2 h1, mem_sphere_zero_iff_norm.2 h2, mem_sphere_zero_iff_norm.2 h3,
      mem_sphere_zero_iff_norm.2 h4⟩, ?_⟩
    rw [ph_dir6 h1, ph_dir6 h3] at hd
    exact hd
  have hg := hmG _ hmem
  have k1 : |(|inner ℝ u w| - 1 / 2)| < m := by rw [abs_lt]; constructor <;> linarith
  have k2 : |(|inner ℝ u' w'| - 1 / 2)| < m := by rw [abs_lt]; constructor <;> linarith
  have k3 : m ≤ 1 / 2 - min (min |inner ℝ u u'| |inner ℝ u w'|) (min |inner ℝ w u'| |inner ℝ w w'|) := by
    rcases le_max_iff.1 hg with h | h
    · rcases le_max_iff.1 h with h | h
      · exact absurd h (not_le.2 k1)
      · exact absurd h (not_le.2 k2)
    · exact h
  have k4 : min (min |inner ℝ u u'| |inner ℝ u w'|) (min |inner ℝ w u'| |inner ℝ w w'|) ≤ 1 / 2 - m / 2 := by linarith
  rcases min_le_iff.1 k4 with h | h
  · rcases min_le_iff.1 h with h | h
    · exact ⟨u, Or.inl rfl, u', Or.inl rfl, h⟩
    · exact ⟨u, Or.inl rfl, w', Or.inr rfl, h⟩
  · rcases min_le_iff.1 h with h | h
    · exact ⟨w, Or.inr rfl, u', Or.inl rfl, h⟩
    · exact ⟨w, Or.inr rfl, w', Or.inr rfl, h⟩
theorem ph_dir6_far {u : R2d} (hu : ‖u‖ = 1) {ω θ : ℝ} (hθ : 0 < θ) (h : ∀ m : ℤ, θ < ‖u - e (ω + m * (Real.pi / 3))‖) :
    θ ^ 6 ≤ ‖Erdos99.dir6 u - Erdos99.dir6 (e ω)‖ := by
  rw [ph_dir6 hu, ph_dir6 (norm_e ω)]
  set z := Erdos99.toC u
  set a := Erdos99.toC (e ω) with ha
  set b := Erdos99.toC (e (ω + Real.pi / 3)) with hb
  have hn : ∀ v : R2d, ‖u - v‖ = ‖z - Erdos99.toC v‖ := fun v => by rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h0 : θ < ‖z - a‖ := by
    have := h 0
    rwa [Int.cast_zero, zero_mul, add_zero, hn] at this
  have h1 : θ < ‖z - b‖ := by
    have := h 1
    rwa [Int.cast_one, one_mul, hn] at this
  have h2 : θ < ‖z - (b - a)‖ := by
    have := h 2
    rwa [show ω + ((2 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi / 3 by push_cast; ring, e_add_two_pi_div_three, hn,
      map_sub] at this
  have h3 : θ < ‖z - -a‖ := by
    have := h 3
    rwa [show ω + ((3 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi by push_cast; ring, e_add_pi, hn, map_neg] at this
  have h4 : θ < ‖z - -b‖ := by
    have := h 4
    rwa [show ω + ((4 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi by push_cast; ring, e_add_pi, hn, map_neg] at this
  have h5 : θ < ‖z - -(b - a)‖ := by
    have := h 5
    rwa [show ω + ((5 : ℤ) : ℝ) * (Real.pi / 3) = ω + Real.pi / 3 + Real.pi / 3 + Real.pi by push_cast; ring, e_add_pi,
      e_add_two_pi_div_three, hn, map_neg, map_sub] at this
  have hq : a ^ 2 - a * b + b ^ 2 = 0 := by
    have hz : b = (1 / 2 + √3 / 2 * Complex.I) * a := by
      rw [ha, hb, ph_toC, ph_toC, e_zero_coord, e_one_coord, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      linear_combination -((√3 : ℂ) / 2 * Complex.sin (ω : ℂ)) * Complex.I_sq
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      have : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      exact_mod_cast this
    rw [hz]
    linear_combination a ^ 2 * ((√3 : ℂ) ^ 2 / 4) * Complex.I_sq - a ^ 2 / 4 * h3
  have hf : z ^ 6 - a ^ 6 = (z - a) * (z - b) * (z - (b - a)) * ((z - -a) * (z - -b) * (z - -(b - a))) := by
    linear_combination (2 * z ^ 4 - (a ^ 2 - a * b + b ^ 2) * z ^ 2 + a ^ 2 * b ^ 2 - a ^ 3 * (a + b)) * hq
  rw [hf, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc θ ^ 6 = θ * θ * θ * (θ * θ * θ) := by ring
    _ ≤ _ := by gcongr
end
end E99Hoop.LargeC
end

section -- E99Hoop.Cut.Cover
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
namespace Cut
variable {Q : Cut} {Y B : Finset R2d} {𝒯 : Finset (Finset R2d)}
open Classical in
def band (Q : Cut) (𝒯 : Finset (Finset R2d)) : Finset (Finset R2d) :=
  𝒯.filter fun T => ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2
theorem mem_band {T : Finset R2d} : T ∈ Q.band 𝒯 ↔ T ∈ 𝒯 ∧ ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
  classical
  exact Finset.mem_filter
theorem GoodLevel.card_band (h : Q.GoodLevel Y 𝒯 B) : ((Q.band 𝒯).card : ℝ) ≤ 1326 * Q.ℓ := by
  classical
  have h1 := h.del.card_le_two_mul (𝒮 := Q.band 𝒯) (fun T hT => (mem_band.1 hT).1)
    (V := Y.filter fun t => |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2)
    fun T hT t ht => Finset.mem_filter.2 ⟨(h.del.triple T (mem_band.1 hT).1).1 ht, (mem_band.1 hT).2 t ht⟩
  have hl := h.len
  have h2 := card_sep_rect_le (S := Y.filter fun t => |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2)
    (h.sep.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := 0) (l₀ := Q.c) (A := Q.ℓ / 2 + 2) (H := 12) (by linarith)
    (by norm_num) fun z hz => by
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hz
      exact ⟨by rwa [sub_zero], h3⟩
  linarith
def slivers (Q : Cut) (𝒯 : Finset (Finset R2d)) : Set R2d := {z | ∃ T ∈ Q.band 𝒯, z ∈ hull T ∧ ∃ a k, Q.Close T a k ∧ z ∉ utri Q.θ a k}
theorem Close.unique {T : Finset R2d} {a b : R2d} {k l : ℕ} (hσ : Q.σ ≤ 1 / 100) (h : Q.Close T a k) (h' : Q.Close T b l) :
    utriSet Q.θ a k = utriSet Q.θ b l := by
  have key : ∀ {a b : R2d} {k l : ℕ}, Q.Close T a k → Q.Close T b l → utriSet Q.θ a k ⊆ utriSet Q.θ b l := by
    rintro a b k l ⟨ha, p, q, r, hT, h1, h2, h3⟩ ⟨hb, p', q', r', hT', h1', h2', h3'⟩
    have one : ∀ t ∈ T, ∀ x ∈ Q.lat, dist t x ≤ Q.σ → x ∈ utriSet Q.θ b l := by
      intro t ht x hx hd
      rcases hT'.mem_iff.1 ht with rfl | rfl | rfl
      · exact Or.inl (partner_unique hσ hx hb hd h1')
      · exact Or.inr (Or.inl (partner_unique hσ hx (lat_nbr hb l) hd h2'))
      · exact Or.inr (Or.inr (partner_unique hσ hx (lat_nbr hb (l + 1)) hd h3'))
    rintro x (rfl | rfl | rfl)
    · exact one p hT.ha _ ha h1
    · exact one q hT.hb _ (lat_nbr ha k) h2
    · exact one r hT.hc _ (lat_nbr ha (k + 1)) h3
  exact Set.Subset.antisymm (key h h') (key h' h)
theorem GoodLevel.volume_slivers (h : Q.GoodLevel Y 𝒯 B) : volume (Q.slivers 𝒯) ≤ ENNReal.ofReal (1326 * Q.ℓ * (288 * Q.σ)) := by
  classical
  have h1 : Q.slivers 𝒯 ⊆ ⋃ T ∈ Q.band 𝒯, {z | z ∈ hull T ∧ ∃ a k, Q.Close T a k ∧ z ∉ utri Q.θ a k} := by
    rintro z ⟨T, hT, hz⟩
    exact Set.mem_iUnion₂.2 ⟨T, hT, hz⟩
  have h0 := h.σ0
  refine (measure_mono h1).trans ((volume_biUnion_le _ _ (by positivity : 0 ≤ 288 * Q.σ) fun T _ => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.card_band (by positivity))))
  by_cases hT : ∃ a k, Q.Close T a k
  · obtain ⟨a, k, hc⟩ := hT
    refine (measure_mono ?_).trans (hc.diff_le h.σ1)
    rintro z ⟨hz, b, l, hc', hn⟩
    refine ⟨hz, ?_⟩
    rwa [utri, show ({a, nbr Q.θ a k, nbr Q.θ a (k + 1)} : Set R2d) = utriSet Q.θ b l from hc.unique h.σ1 hc']
  · refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans (by positivity)
    rintro z ⟨-, a, k, hc, -⟩
    exact hT ⟨a, k, hc⟩
theorem GoodLevel.cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (B : Finset R2d), Q.GoodLevel Y 𝒯 B →
    (volume ({z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri))).toReal ≤ C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h => ?_⟩
  have h0 := h.σ0
  have hl := h.len
  have hsub : {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri) ⊆
      Q.slivers 𝒯 ∪ ({z : R2d | ∃ b ∈ B, dist z b ≤ 4} ∪
        {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5}) := by
    rintro z ⟨⟨hz, h1, h2⟩, hn⟩
    have hz' : |Q.ps z| ≤ Q.ℓ / 2 := hz
    have hslab : z ∈ slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) (Q.c - 20) (Q.c + 20) := mem_slab.2 ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (h.clean.2 hslab)
    have hA := h.clean.1 T hT ⟨z, hzT, hslab⟩
    have h3 := (h.del.triple T hT).2.1
    by_cases hc : centroid T ∈ Q.column
    swap
    · exact Or.inr (Or.inr ⟨(far_end hA h3 hc hzT hz').1, hz', h1, h2⟩)
    have hcor : ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
      intro t ht
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have k1 := (lv_sub_le (Q := Q) t z).trans (hA.dist_le_two_of_mem ht' hzT)
      have k2 := (lv_sub_le (Q := Q) z t).trans (hA.dist_le_two_of_mem hzT ht')
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, ps_corner hA h3 hc ht⟩
    obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    rcases h.tri_near hT ht (hcor t ht).1 (by linarith [(hcor t ht).2]) with ⟨a, k, hcl⟩ | ⟨b, hb, hd⟩
    · refine Or.inl ⟨T, mem_band.2 ⟨hT, hcor⟩, hzT, a, k, hcl, fun hzu => ?_⟩
      by_cases hab : ∃ t ∈ T, Q.Above t
      · exact hn (Or.inl (Set.mem_iUnion₂.2 ⟨T, mem_up.2 ⟨hT, hA, hc, hab⟩, hzT⟩))
      · rw [hcl.above h.σ1, not_not] at hab
        exact hn (Or.inr ⟨a, hcl.1, k, hab.1, hab.2.1, hab.2.2, hzu⟩)
    · refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
      have := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
      linarith [dist_triangle z t b]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h.volume_slivers ((measure_union_le _ _).trans (add_le_add (volume_near_le B) (ends_area (by linarith))))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) B.card])]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith
theorem GoodLevel.below : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (B : Finset R2d), Q.GoodLevel Y 𝒯 B →
    (volume (Q.upSet 𝒯 ∩ Q.lowTri)).toReal ≤ C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h => ?_⟩
  have h0 := h.σ0
  have hl := h.len
  set N : Set R2d := ⋃ a ∈ Q.lat, ⋃ k : ℕ, ⋃ b ∈ Q.lat, ⋃ l : ℕ, ⋃ _ : utriSet Q.θ a k ≠ utriSet Q.θ b l, utri Q.θ a k ∩ utri Q.θ b l with hN
  have hN0 : volume N = 0 := by
    have hcount := countable_unitLattice Q.θ Q.o
    refine (measure_biUnion_null_iff hcount).2 fun a ha => measure_iUnion_null fun k => (measure_biUnion_null_iff hcount).2 fun b hb =>
      measure_iUnion_null fun l => measure_iUnion_null fun hne => ?_
    exact aedisjoint_utri ha hb hne
  have hsub : Q.upSet 𝒯 ∩ Q.lowTri ⊆ Q.slivers 𝒯 ∪ ({z : R2d | ∃ b ∈ B, dist z b ≤ 4} ∪ N) := by
    rintro z ⟨hz, b, hb, l, l1, l2, l3, hzl⟩
    obtain ⟨T, hTu, hzT⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨hT, hA, hc, hab⟩ := mem_up.1 hTu
    have h3 := (h.del.triple T hT).2.1
    obtain ⟨p, hp, hpa⟩ := hab
    have hzc : Q.lv z ≤ Q.c + 1 := by
      have := (lv_sub_le (Q := Q) z b).trans (dist_le_of_mem_utri (show z ∈ utri Q.θ b l from hzl))
      linarith
    have hpc := hpa.lv_gt h.σ1
    have hcor : ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
      intro t ht
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have k1 := (lv_sub_le (Q := Q) t z).trans (hA.dist_le_two_of_mem ht' hzT)
      have k2 := (lv_sub_le (Q := Q) p t).trans (hA.dist_le_two hp ht)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, ps_corner hA h3 hc ht⟩
    rcases h.tri_near hT hp (hcor p hp).1 (by linarith [(hcor p hp).2]) with ⟨a, k, hcl⟩ | ⟨b', hb', hd⟩
    · by_cases hzu : z ∈ utri Q.θ a k
      · refine Or.inr (Or.inr ?_)
        have hne : utriSet Q.θ a k ≠ utriSet Q.θ b l := by
          intro heq
          refine (hcl.above h.σ1).1 ⟨p, hp, hpa⟩ ?_
          have low : ∀ x ∈ utriSet Q.θ a k, Q.lv x ≤ Q.c := by
            intro x hx
            rw [heq] at hx
            rcases hx with rfl | rfl | rfl
            · exact l1
            · exact l2
            · exact l3
          exact ⟨low _ (Or.inl rfl), low _ (Or.inr (Or.inl rfl)), low _ (Or.inr (Or.inr rfl))⟩
        simp only [hN, Set.mem_iUnion]
        exact ⟨a, hcl.1, k, b, hb, l, hne, hzu, hzl⟩
      · exact Or.inl ⟨T, mem_band.2 ⟨hT, hcor⟩, hzT, a, k, hcl, hzu⟩
    · refine Or.inr (Or.inl ⟨b', hb', ?_⟩)
      have := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
      linarith [dist_triangle z p b']
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h.volume_slivers ((measure_union_le _ _).trans (add_le_add (volume_near_le B) hN0.le))).trans ?_
  rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith
end Cut
end
end E99Hoop
end

section -- E99Hoop.Exchange.Move
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
namespace Mv
structure Num (R E ρ h δ S : ℝ) : Prop where
  hR : 0 < R
  hE : 0 ≤ E
  hρ : 0 < ρ
  hh : 0 < h
  hh8 : h ≤ 1 / 8
  hδ : 0 < δ
  hδ8 : δ ≤ 1 / 8
  hS : 0 ≤ S
  a : 300 * (S + 2) ^ 2 * E ≤ δ ^ 2 * R
  b : 8 * (S + 2) ^ 2 ≤ δ * R
  c : 100 * (S + 1) * (E + 1) ≤ h * (R * ρ)
  ρδ : ρ * (S + 1) ≤ δ / 8
  ρh : ρ * (S + 1) ≤ h / 8
section Numbers
variable {R E ρ h δ S : ℝ}
theorem Num.big (N : Num R E ρ h δ S) : 100 + 100 * S + 100 * E ≤ h * (R * ρ) := by
  have h1 := N.c
  have h2 := mul_nonneg N.hS N.hE
  linarith
theorem Num.hL (N : Num R E ρ h δ S) : h * (R * ρ) ≤ R * ρ / 8 := by
  have h1 := mul_le_mul_of_nonneg_right N.hh8 (mul_pos N.hR N.hρ).le
  linarith
theorem Num.ρ_le (N : Num R E ρ h δ S) : ρ ≤ 1 / 64 := by
  have h1 := N.ρδ
  have h2 := mul_nonneg N.hρ.le N.hS
  have h3 := N.hδ8
  linarith
theorem Num.LR (N : Num R E ρ h δ S) : R * ρ ≤ R / 64 := by
  have h1 := mul_le_mul_of_nonneg_left N.ρ_le N.hR.le
  linarith
theorem Num.ends (N : Num R E ρ h δ S) : (S + 1) * (2 * E + 2 + 2 * R * ρ ^ 2) ≤ h * (R * ρ) := by
  have h1 := N.c
  have h2 : R * ρ * (ρ * (S + 1)) ≤ R * ρ * (h / 8) := mul_le_mul_of_nonneg_left N.ρh (mul_pos N.hR N.hρ).le
  have h3 : 0 < h * (R * ρ) := mul_pos N.hh (mul_pos N.hR N.hρ)
  nlinarith
end Numbers
section Core
variable {A : Finset R2d} {o : R2d} {x ρ h κ δ S E ε : ℝ} {Q : Cut}
theorem wpos_eq (hQ : InWindow A o x ρ h κ Q) (z : R2d) : wpos A o x z = Q.ps z := by
  rw [wpos, ← hQ.z₀, ← hQ.φ]
theorem wlvl_eq (hQ : InWindow A o x ρ h κ Q) (z : R2d) : wlvl A o x z = Q.lv z := by
  rw [wlvl, ← hQ.z₀, ← hQ.φ]
theorem z₀_eq (hQ : InWindow A o x ρ h κ Q) : Q.z₀ = o + radius A • e (Q.φ + π / 2) := by
  rw [hQ.z₀, hQ.φ, sub_add_cancel]
theorem half_eq (hQ : InWindow A o x ρ h κ Q) : Q.ℓ / 2 = radius A * ρ * (1 / 2 - h) := by
  rw [hQ.ℓ]
  ring
theorem abs_ps_sub_le (z w : R2d) : |Q.ps z - Q.ps w| ≤ dist z w := by
  rw [Cut.ps, Cut.ps, pos_sub, dist_eq_norm]
  have h1 := abs_real_inner_le_norm (z - w) (e Q.φ)
  rwa [norm_e, mul_one] at h1
theorem dist_z₀_le (z : R2d) : dist z Q.z₀ ≤ |Q.ps z| + |Q.lv z| := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_pos_lvl Q.z₀ Q.φ, pos, pos, lvl, lvl, sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero, add_sq, sq_abs, sq_abs]
  have h1 := mul_nonneg (abs_nonneg (Q.ps z)) (abs_nonneg (Q.lv z))
  have h2 : (inner ℝ (z - Q.z₀) (e Q.φ) : ℝ) = Q.ps z := rfl
  have h3 : (inner ℝ (z - Q.z₀) (e (Q.φ + π / 2)) : ℝ) = Q.lv z := rfl
  rw [h2, h3]
  linarith
theorem norm_smul_e (s α : ℝ) : ‖s • e α‖ = |s| := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
theorem shift (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {z u : R2d} (hz : z ∈ hull A) (hp : |Q.ps z| ≤ radius A * ρ) (hl : -(radius A / 2) ≤ Q.lv z)
    (hu0 : |inner ℝ u (e Q.φ)| ≤ S + 1) (hu1 : inner ℝ u (e (Q.φ + π / 2)) ≤ -(δ / 2)) (hu : ‖u‖ ≤ S + 2) : z + u ∈ interior (hull A) := by
  have h1 := N.big
  have h2 := N.hL
  have h3 := N.LR
  have h4 := N.hS
  have h5 := N.hE
  have h6 := N.hR
  rw [Cut.ps, z₀_eq hQ] at hp
  rw [Cut.lv, z₀_eq hQ] at hl
  exact shift_mem (φ := Q.φ) (convex_convexHull ℝ _) hin hout N.hS N.hδ N.ρδ N.hR N.hE N.a (by linarith) N.b hz hp hl hu0 hu1 hu
theorem lv_le (hQ : InWindow A o x ρ h κ Q) (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {z : R2d} (hz : z ∈ hull A) : Q.lv z ≤ E := by
  rw [Cut.lv, z₀_eq hQ]
  exact lvl_le (hout z hz)
theorem coords {g z : R2d} {s η : ℝ} (hg : ‖g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ η) :
    |Q.ps g - Q.ps z + s| ≤ η ∧ |Q.lv g - Q.lv z - 2 * δ| ≤ η := by
  set r := g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) with hr
  have h1 := (abs_real_inner_le_norm r (e Q.φ)).trans (by rw [norm_e, mul_one])
  have h2 := (abs_real_inner_le_norm r (e (Q.φ + π / 2))).trans (by rw [norm_e, mul_one])
  have e1 : (inner ℝ r (e Q.φ) : ℝ) = Q.ps g - Q.ps z + s := by
    rw [Cut.ps, Cut.ps, pos_sub, hr, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp']
    ring
  have e2 : (inner ℝ r (e (Q.φ + π / 2)) : ℝ) = Q.lv g - Q.lv z - 2 * δ := by
    rw [Cut.lv, Cut.lv, lvl_sub, hr, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp]
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1.trans hg, h2.trans hg⟩
def way (Q : Cut) (s δ : ℝ) : R2d := s • e Q.φ - δ • e (Q.φ + π / 2)
theorem way_ps (s δ : ℝ) : (inner ℝ (way Q s δ) (e Q.φ) : ℝ) = s := by
  rw [way, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp']
  ring
theorem way_lv (s δ : ℝ) : (inner ℝ (way Q s δ) (e (Q.φ + π / 2)) : ℝ) = -δ := by
  rw [way, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp]
  ring
theorem norm_way_le {s : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) : ‖way Q s δ‖ ≤ s + δ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul_e, norm_smul_e, abs_of_nonneg hs, abs_of_nonneg hδ]
theorem kept_facts (hQ : InWindow A o x ρ h κ Q) (hκ1 : κ ≤ 1) (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {p : R2d} (hp : p ∈ kept A Q) :
    p ∈ hull A ∧ |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q.c - 1 ≤ Q.lv p ∧ Q.lv p ≤ E := by
  classical
  rw [kept, Finset.mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : p ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 h1)
  refine ⟨h4, h2, h3, ?_, lv_le hQ hout h4⟩
  rcases h3 with h5 | ⟨a, -, h6, h7⟩
  · linarith
  · have h8 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p a)).1
    change -dist p a ≤ Q.lv p - Q.lv a at h8
    rw [hQ.σ] at h6
    linarith
def box (Q : Cut) (a b a' b' : ℝ) : Set R2d := {z | (a ≤ Q.ps z ∧ Q.ps z ≤ b) ∧ a' ≤ Q.lv z ∧ Q.lv z ≤ b'}
theorem vol_box {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume (box Q a b a' b') = ENNReal.ofReal ((b' - a') * (b - a)) := rect_area Q.z₀ Q.φ h h'
theorem vol_box_real {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume.real (box Q a b a' b') = (b' - a') * (b - a) := by
  rw [measureReal_def, vol_box h h', ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
theorem vol_box_ne_top {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume (box Q a b a' b') ≠ ⊤ := by
  rw [vol_box h h']
  exact ENNReal.ofReal_ne_top
def badK (A : Finset R2d) (Q : Cut) (θ : ℝ) (o₀ d : R2d) (K : Finset R2d) (h L : ℝ) : Set R2d :=
  {z | z ∈ hull A ∧ ∃ y ∈ unitLattice θ o₀, z - y ∈ dT θ d ∧ ((∃ p ∈ K, dist y p < 1) ∨ (y ∉ interior (hull A) ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ -(h / 4 * L) ≤ Q.lv z))}
def target (A : Finset R2d) (Q : Cut) (d : R2d) (δ h S L E m : ℝ) : Set R2d :=
  highD Q d ∪ (topPart A Q \ Q.lowD d) ∪ lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10) ∪
    (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L) ∪ box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L)) ∪
    (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-m) E ∪ box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-m) E)
theorem bad_subset (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) (hε : δ ^ 2 = 16 * ε) (hκ0 : 0 ≤ κ) (hκε : κ ≤ ε) {θ s : ℝ} {o₀ d q y₀ : R2d} (hs0 : 0 ≤ s) (hsS : s ≤ S)
    (hmap : ∀ y ∈ unitLattice θ o₀, Blk.mo q (Q.θ - θ) y₀ y ∈ Q.lat)
    (hG : ∀ z, dist z Q.z₀ ≤ 3 * (radius A * ρ) → ‖Blk.mo q (Q.θ - θ) y₀ z - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ 2 * ε)
    {K : Finset R2d} (hK : ∀ p ∈ K, ∃ p₀ ∈ kept A Q, p = p₀ + way Q s δ) :
    badK A Q θ o₀ d K h (radius A * ρ) ⊆ Blk.mo q (Q.θ - θ) y₀ ⁻¹'
      target A Q (rot (Q.θ - θ) d) δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2) := by
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n4 := N.hS
  have n5 := N.hE
  have n6 := N.hR
  have n7 := N.hδ
  have n8 := N.hδ8
  have hεδ : ε ≤ δ / 128 := by nlinarith
  have hε1 : ε ≤ 1 / 1024 := by linarith
  have hε0 : 0 ≤ ε := hκ0.trans hκε
  have hhalf := half_eq hQ
  have hlo := hQ.lo
  have hhi := hQ.hi
  set R := radius A with hRdef
  set L := R * ρ with hLdef
  have hhL : Q.ℓ / 2 = L / 2 - h * L := by
    rw [hhalf]
    ring
  have hlo' : -(3 * (h * L)) ≤ Q.c := by linarith
  have hhi' : Q.c ≤ -(h * L / 2) := by linarith
  rintro z ⟨hz, y, hy, hzy, hcase⟩
  have hzy1 : dist z y ≤ 1 := by
    rw [dist_eq_norm]
    exact norm_le_of_mem_dT hzy
  have hzE := lv_le hQ hout hz
  rw [Set.mem_preimage]
  have hD := mo_mem_D Q (c := y₀) (q := q) hzy
  have hyL := hmap y hy
  have hGG : dist (Blk.mo q (Q.θ - θ) y₀ z) (Blk.mo q (Q.θ - θ) y₀ y) ≤ 1 := by
    rwa [dist_eq_norm, Blk.mo_sub, norm_rot, ← dist_eq_norm]
  have hGz := hG z
  have hGy := hG y
  set g := Blk.mo q (Q.θ - θ) y₀ z with hg
  set f := Blk.mo q (Q.θ - θ) y₀ y with hf
  have key : ∀ (_ : |Q.ps z| ≤ L) (_ : -(R / 2) ≤ Q.lv z) (_ : dist z Q.z₀ ≤ 3 * L) (_ : Q.c < Q.lv f) (_ : Q.c - 10 ≤ Q.lv g) (_ : |Q.ps g| ≤ L)
      (_ : g ∈ hull A → Q.ℓ / 2 < |Q.ps g| → g ∈ (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L) ∪
        box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L)) ∪ (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-(E + 1 + 2 * R * ρ ^ 2)) E ∪
        box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-(E + 1 + 2 * R * ρ ^ 2)) E)),
      g ∈ target A Q (rot (Q.θ - θ) d) δ h S L E (E + 1 + 2 * R * ρ ^ 2) := by
    intro k1 k2 k3 k4 k5 k6 k7
    by_cases hgH : g ∈ hull A
    · rcases lt_or_ge (Q.ℓ / 2) (|Q.ps g|) with h1 | h1
      · rcases k7 hgH h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2
      · by_cases h2 : g ∈ Q.lowD (rot (Q.θ - θ) d)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (show f ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨hyL, k4⟩) ⟨hD, h2⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hgH, h1, k5⟩, h2⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨hgH, ?_, k6, k5⟩))
      have h1 := hGz k3
      obtain ⟨h2, h3⟩ := coords h1
      rw [abs_le] at h2 h3
      have e1 : g - (3 * δ) • e (Q.φ + π / 2) = z + (g - z - (3 * δ) • e (Q.φ + π / 2)) := by abel
      rw [e1]
      refine interior_subset (shift hQ N hin hout hz k1 k2 ?_ ?_ ?_)
      · rw [inner_sub_left, real_inner_smul_left, inner_e_perp', mul_zero, sub_zero, ← pos_sub Q.z₀]
        change |Q.ps g - Q.ps z| ≤ _
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [inner_sub_left, real_inner_smul_left, inner_e_self, mul_one, ← lvl_sub Q.z₀]
        change Q.lv g - Q.lv z - 3 * δ ≤ _
        linarith [h3.2]
      · have e2 : g - z - (3 * δ) • e (Q.φ + π / 2) = (g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))) - (s • e Q.φ + δ • e (Q.φ + π / 2)) := by
          rw [show (3 * δ) • e (Q.φ + π / 2) = (2 * δ) • e (Q.φ + π / 2) + δ • e (Q.φ + π / 2) by rw [← add_smul]; congr 1; ring]
          abel
        rw [e2]
        have h4 := norm_sub_le (g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))) (s • e Q.φ + δ • e (Q.φ + π / 2))
        have h5 := norm_add_le (s • e Q.φ) (δ • e (Q.φ + π / 2))
        rw [norm_smul_e, norm_smul_e, abs_of_nonneg hs0, abs_of_pos n7] at h5
        linarith
  rcases hcase with ⟨p, hp, hd⟩ | ⟨hyi, hps, hlv⟩
  ·
    obtain ⟨p₀, hp₀, rfl⟩ := hK p hp
    obtain ⟨c1, c2, c3, c4, c5⟩ := kept_facts hQ (by linarith) hout hp₀
    have hway := norm_way_le (Q := Q) hs0 n7.le
    have d1 : dist p₀ (p₀ + way Q s δ) ≤ S + 1 := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      linarith
    have d2 : dist z p₀ ≤ S + 3 := by
      have h1 := dist_triangle z y p₀
      have h2 := dist_triangle y (p₀ + way Q s δ) p₀
      rw [dist_comm (p₀ + way Q s δ) p₀] at h2
      linarith
    have d3 : dist p₀ Q.z₀ ≤ L := by
      have h1 := dist_z₀_le (Q := Q) p₀
      have h2 : |Q.lv p₀| ≤ 3 * (h * L) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have d4 : dist z Q.z₀ ≤ 3 * L := by
      have h1 := dist_triangle z p₀ Q.z₀
      linarith
    have d5 : dist y Q.z₀ ≤ 3 * L := by
      have h1 := dist_triangle y z Q.z₀
      have h2 := dist_triangle z p₀ Q.z₀
      rw [dist_comm y z] at h1
      linarith
    have c2' := abs_le.1 c2
    have hzp := abs_le.1 ((abs_ps_sub_le (Q := Q) z p₀).trans d2)
    have hzl := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ z p₀).trans d2)
    change -(S + 3) ≤ Q.lv z - Q.lv p₀ ∧ Q.lv z - Q.lv p₀ ≤ S + 3 at hzl
    have hfy : ‖f + way Q s δ - y - δ • e (Q.φ + π / 2)‖ ≤ 2 * ε := by
      have e1 : f + way Q s δ - y - δ • e (Q.φ + π / 2) = f - y - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) := by
        rw [way, two_mul, add_smul]
        abel
      rw [e1]
      exact hGy d5
    have hhigh : Q.c < Q.lv f := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := c3.one_le_dist hyL hc n7.le (by linarith) hfy (room_five (by rw [hQ.σ]; exact hκ0) (by rw [hQ.σ]; exact hκε) hε1 hε)
      rw [dist_comm] at h1
      linarith
    have hgp : dist g p₀ ≤ 3 := by
      have e1 : g - p₀ = (g - f) + ((f + way Q s δ - y - δ • e (Q.φ + π / 2)) + ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2))) := by abel
      rw [dist_eq_norm, e1]
      have h1 := norm_add_le (g - f) ((f + way Q s δ - y - δ • e (Q.φ + π / 2)) + ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2)))
      have h2 := norm_add_le (f + way Q s δ - y - δ • e (Q.φ + π / 2)) ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2))
      have h3 := norm_add_le (y - (p₀ + way Q s δ)) (δ • e (Q.φ + π / 2))
      rw [norm_smul_e, abs_of_pos n7, ← dist_eq_norm] at h3
      rw [← dist_eq_norm] at h1
      linarith
    have hgps := abs_le.1 ((abs_ps_sub_le (Q := Q) g p₀).trans hgp)
    have hglv := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ g p₀).trans hgp)
    change -3 ≤ Q.lv g - Q.lv p₀ ∧ Q.lv g - Q.lv p₀ ≤ 3 at hglv
    refine key (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) d4 hhigh (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) fun hgH hgl => Or.inl ?_
    have hgE := lv_le hQ hout hgH
    rcases lt_abs.1 hgl with h1 | h1
    · exact Or.inl ⟨⟨h1.le, by linarith⟩, by linarith, by linarith⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  ·
    have hps' := abs_le.1 hps
    have hlv' : -(h * L / 4) ≤ Q.lv z := by linarith
    have hpsL : |Q.ps z| ≤ L := hps.trans (by linarith)
    have d4 : dist z Q.z₀ ≤ 3 * L := by
      have h1 := dist_z₀_le (Q := Q) z
      have h2 : |Q.lv z| ≤ h * L := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨h2, h3⟩ := coords (hGz d4)
    rw [abs_le] at h2 h3
    have hgf := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ g f).trans hGG)
    change -1 ≤ Q.lv g - Q.lv f ∧ Q.lv g - Q.lv f ≤ 1 at hgf
    refine key hpsL (by linarith) d4 (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) fun hgH hgl => Or.inr ?_
    have hgE := lv_le hQ hout hgH
    have hzo : R - (E + 1) ≤ dist z o := by
      have h4 : R - E ≤ dist y o := by
        by_contra h5
        rw [not_le] at h5
        exact hyi (interior_mono hin (Metric.ball_subset_interior_closedBall (Metric.mem_ball.2 h5)))
      have h5 := dist_triangle y z o
      rw [dist_comm y z] at h5
      linarith
    have hzl : -(E + 1 + 2 * R * ρ ^ 2) ≤ Q.lv z := by
      have h4 : |pos (o + R • e (Q.φ + π / 2)) Q.φ z| ≤ R * ρ := by
        rw [← z₀_eq hQ]
        exact hpsL
      have h5 : -R ≤ lvl (o + R • e (Q.φ + π / 2)) Q.φ z := by
        rw [← z₀_eq hQ]
        change -R ≤ Q.lv z
        linarith
      have h6 := lvl_ge N.hρ.le (by linarith [N.ρ_le]) n6 (by linarith) hzo h4 h5
      rwa [← z₀_eq hQ] at h6
    rcases lt_abs.1 hgl with h1 | h1
    · exact Or.inl ⟨⟨h1.le, by linarith⟩, by linarith, hgE⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, hgE⟩
theorem vol_target (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) (d : R2d) :
    volume (target A Q d δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2)) ≠ ⊤ ∧
      volume.real (target A Q d δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2)) ≤
        volume.real (topPart A Q \ Q.lowD d) + 40 * (h + δ) * (radius A * ρ) := by
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n4 := N.hS
  have n5 := N.hE
  have n6 := N.hR
  have n7 := N.hδ
  have n8 := N.hδ8
  have n9 := N.ends
  have hlo := hQ.lo
  set R := radius A with hRdef
  set L := R * ρ with hLdef
  have hm : 0 ≤ E + 1 + 2 * R * ρ ^ 2 := by positivity
  have hHc : IsCompact (hull A) := A.finite_toSet.isCompact_convexHull ℝ
  have hHf : volume (hull A) ≠ ⊤ := hHc.measure_ne_top
  have hlay : volume (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≤ ENNReal.ofReal (2 * L * (3 * δ)) := by
    refine layer hHc.isClosed.measurableSet hHf Q.z₀ Q.φ _ (by linarith) (by linarith) fun z hz h1 h2 => ?_
    rw [sub_eq_add_neg]
    refine interior_subset (shift hQ N hin hout hz h1 ?_ ?_ ?_ ?_)
    · change Q.c - 10 ≤ Q.lv z at h2
      linarith
    · rw [inner_neg_left, real_inner_smul_left, inner_e_perp', mul_zero, neg_zero, abs_zero]
      linarith
    · rw [inner_neg_left, real_inner_smul_left, inner_e_self, mul_one]
      linarith
    · rw [norm_neg, norm_smul_e, abs_of_pos (by linarith)]
      linarith
  have f0 : volume (highD Q d) ≠ ⊤ := by
    rw [volume_highD]
    exact ENNReal.zero_ne_top
  have f1 : volume (topPart A Q \ Q.lowD d) ≠ ⊤ := measure_ne_top_of_subset (fun z hz => hz.1.1) hHf
  have f2 : volume (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlay
  have v0 : volume.real (highD Q d) = 0 := by rw [measureReal_def, volume_highD, ENNReal.toReal_zero]
  have v2 : volume.real (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≤ 2 * L * (3 * δ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlay
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))] at h1
  have b1 : Q.ℓ / 2 ≤ Q.ℓ / 2 + 3 := by linarith
  have b2 : -(Q.ℓ / 2 + 3) ≤ -(Q.ℓ / 2) := by linarith
  have b3 : -(4 * (h * L)) ≤ h * L := by linarith
  have b4 : Q.ℓ / 2 ≤ Q.ℓ / 2 + (S + 1) := by linarith
  have b5 : -(Q.ℓ / 2 + (S + 1)) ≤ -(Q.ℓ / 2) := by linarith
  have b6 : -(E + 1 + 2 * R * ρ ^ 2) ≤ E := by linarith
  have g3 := measureReal_union_le (μ := volume) (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L)) (box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L))
  have g4 := measureReal_union_le (μ := volume) (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-(E + 1 + 2 * R * ρ ^ 2)) E)
    (box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-(E + 1 + 2 * R * ρ ^ 2)) E)
  rw [vol_box_real b1 b3, vol_box_real b2 b3] at g3
  rw [vol_box_real b4 b6, vol_box_real b5 b6] at g4
  have f3 := measure_union_ne_top (vol_box_ne_top (Q := Q) b1 b3) (vol_box_ne_top (Q := Q) b2 b3)
  have f4 := measure_union_ne_top (vol_box_ne_top (Q := Q) b4 b6) (vol_box_ne_top (Q := Q) b5 b6)
  refine ⟨measure_union_ne_top (measure_union_ne_top (measure_union_ne_top (measure_union_ne_top f0 f1) f2) f3) f4, ?_⟩
  rw [target]
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) v2)) g3)) g4).trans ?_
  rw [v0]
  have h1 : 0 ≤ δ * L := mul_nonneg n7.le (by linarith)
  linarith
end Core
theorem exists_long (a : ℝ) (ha : 0 ≤ a) : ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → 0 < D ∧ a * (11 / 10 * √D + 1) ≤ D / 2 := by
  refine ⟨max 1 ((5 * a) ^ 2), fun D hD => ?_⟩
  have h1 : 1 ≤ D := (le_max_left _ _).trans hD
  have h2 : 5 * a ≤ √D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hD)
  have h3 : 1 ≤ √D := Real.one_le_sqrt.2 h1
  have h4 := Real.mul_self_sqrt (show 0 ≤ D by linarith)
  have h5 : 5 * a * √D ≤ √D * √D := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg D)
  have h6 : a * 1 ≤ a * √D := mul_le_mul_of_nonneg_left h3 ha
  exact ⟨by linarith, by linarith⟩
theorem exists_num {ρ h δ S : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hS : 0 ≤ S) (h1 : ρ * (S + 1) ≤ δ / 8)
    (h2 : ρ * (S + 1) ≤ h / 8) : ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → Num (D / 2) (11 / 10 * √D) ρ h δ S := by
  set a₁ := 300 * (S + 2) ^ 2 / δ ^ 2 with ha₁
  set a₂ := 8 * (S + 2) ^ 2 / δ with ha₂
  set a₃ := 100 * (S + 1) / (h * ρ) with ha₃
  have p₁ : 0 ≤ a₁ := by positivity
  have p₂ : 0 ≤ a₂ := by positivity
  have p₃ : 0 ≤ a₃ := by positivity
  obtain ⟨D₀, hD⟩ := exists_long (a₁ + a₂ + a₃) (by positivity)
  refine ⟨D₀, fun D hDD => ?_⟩
  obtain ⟨k0, k1⟩ := hD D hDD
  set E := 11 / 10 * √D with hE
  have hE0 : 0 ≤ E := by positivity
  have q₁ := mul_nonneg p₁ (show 0 ≤ E + 1 by linarith)
  have q₂ := mul_nonneg p₂ (show 0 ≤ E + 1 by linarith)
  have q₃ := mul_nonneg p₃ (show 0 ≤ E + 1 by linarith)
  have q₄ := mul_nonneg p₂ hE0
  have r₁ : a₁ * E ≤ D / 2 := by linarith
  have r₂ : a₂ ≤ D / 2 := by linarith
  have r₃ : a₃ * (E + 1) ≤ D / 2 := by linarith
  refine ⟨by linarith, hE0, hρ, hh, hh8, hδ, hδ8, hS, ?_, ?_, ?_, h1, h2⟩
  · have h3 : δ ^ 2 * (a₁ * E) = 300 * (S + 2) ^ 2 * E := by
      rw [ha₁]
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left r₁ (sq_nonneg δ)
  · have h3 : δ * a₂ = 8 * (S + 2) ^ 2 := by
      rw [ha₂]
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left r₂ hδ.le
  · have h3 : h * ρ * (a₃ * (E + 1)) = 100 * (S + 1) * (E + 1) := by
      rw [ha₃]
      field_simp
    rw [← h3, show h * (D / 2 * ρ) = h * ρ * (D / 2) by ring]
    exact mul_le_mul_of_nonneg_left r₃ (by positivity)
end Mv
open Mv
theorem windowMove : WindowMove := by
  classical
  refine ⟨40, by norm_num, fun τ₀ h δ hτ hh hh8 hδ hδ8 => ?_⟩
  set ε := δ ^ 2 / 16 with hεdef
  have hε : 0 < ε := by positivity
  have hε16 : δ ^ 2 = 16 * ε := by
    rw [hεdef]
    ring
  obtain ⟨S, hS, η, hη, hslide⟩ := exists_slide hτ hε
  refine ⟨min η (ε / 4), by positivity, S, hS, min (δ / 8 / (S + 1)) (h / 8 / (S + 1)), by positivity, fun κ ρ hκ hκ₀ hρ hρ₀ => ?_⟩
  have hS1 : 0 < S + 1 := by linarith
  have h1 : ρ * (S + 1) ≤ δ / 8 := (le_div_iff₀ hS1).1 (hρ₀.trans (min_le_left _ _))
  have h2 : ρ * (S + 1) ≤ h / 8 := (le_div_iff₀ hS1).1 (hρ₀.trans (min_le_right _ _))
  obtain ⟨D₀, hD₀⟩ := exists_num hρ hh hh8 hδ hδ8 hS h1 h2
  refine ⟨D₀, fun A k v o hH hrd hD x Q hQ htilt θ o₀ d hθ _ => ?_⟩
  have N : Num (radius A) (11 / 10 * √(Metric.diam (A : Set R2d))) ρ h δ S := hD₀ _ hD
  set E := 11 / 10 * √(Metric.diam (A : Set R2d)) with hE
  have hin : Metric.closedBall o (radius A - E) ⊆ hull A := hrd.inside
  have hout : ∀ z ∈ hull A, dist z o ≤ radius A + E := hrd.outer
  have hκε : κ ≤ ε := by linarith [hκ₀.trans (min_le_right _ _)]
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n5 := N.hE
  have hε1 : ε ≤ 1 / 1024 := by nlinarith
  obtain ⟨l, hl, hl2⟩ := Slides.exists_near θ (o₀ - Q.z₀)
  set y₀ := o₀ + l with hy₀
  have hy₀L : unitLattice θ y₀ = unitLattice θ o₀ := unitLattice_eq_of_mem (add_mem_unitLattice (self_mem_unitLattice θ o₀) hl)
  have hy₀z : dist y₀ Q.z₀ ≤ 2 := by
    rwa [dist_eq_norm, hy₀, add_sub_right_comm]
  obtain ⟨s, hs0, hsS, q, hq, hqs⟩ := hslide Q (by
    rw [hQ.φ]
    exact htilt.trans (min_le_left _ _)) (y₀ + (2 * δ) • e (Q.φ + π / 2))
  have hmap : ∀ y ∈ unitLattice θ o₀, Blk.mo q (Q.θ - θ) y₀ y ∈ Q.lat := fun y hy => by
    rw [← hy₀L] at hy
    exact Blk.mo_mem hq hy
  have hG : ∀ z, dist z Q.z₀ ≤ 3 * (radius A * ρ) → ‖Blk.mo q (Q.θ - θ) y₀ z - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ 2 * ε := by
    intro z hz
    refine (norm_mo_sub_le _ _ _ _ _).trans ?_
    have h3 : q - y₀ - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) = q - (y₀ + (2 * δ) • e (Q.φ + π / 2)) + s • e Q.φ := by abel
    rw [h3]
    have h4 : ‖z - y₀‖ ≤ 4 * (radius A * ρ) := by
      rw [← dist_eq_norm]
      have h5 := dist_triangle_right z y₀ Q.z₀
      linarith
    have h5 : |Q.θ - θ| * ‖z - y₀‖ ≤ |Q.θ - θ| * (4 * (radius A * ρ)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    rw [abs_sub_comm] at hθ
    linarith [hθ.trans (min_le_right _ _)]
  set K := (kept A Q).image fun p => p + way Q s δ with hKdef
  have hK : ∀ p ∈ K, ∃ p₀ ∈ kept A Q, p = p₀ + way Q s δ := fun p hp => by
    obtain ⟨p₀, h3, h4⟩ := Finset.mem_image.1 hp
    exact ⟨p₀, h3, h4.symm⟩
  have hsep : Sep (A : Set R2d) := fun p hp q hq => hH.sep p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq)
  obtain ⟨hTf, hTv⟩ := vol_target hQ N hin hout (rot (Q.θ - θ) d)
  have hsub := bad_subset (d := d) hQ N hin hout hε16 hκ.le hκε hs0 hsS hmap hG hK
  have hvol := measure_mono (μ := volume) hsub
  rw [Blk.vol_mo_preimage] at hvol
  have hhalf := half_eq hQ
  have hlo := hQ.lo
  have hway := norm_way_le (Q := Q) hs0 hδ.le
  refine ⟨K, badK A Q θ o₀ d K h (radius A * ρ), ?_, ?_, ?_, ?_, ne_top_of_le_ne_top hTf hvol, ?_, ?_, ?_⟩
  · intro p hp p' hp' hne
    obtain ⟨p₀, h3, rfl⟩ := hK p (Finset.mem_coe.1 hp)
    obtain ⟨p₁, h4, rfl⟩ := hK p' (Finset.mem_coe.1 hp')
    rw [dist_add_right]
    rw [kept, Finset.mem_filter] at h3 h4
    exact hsep p₀ (Finset.mem_coe.2 h3.1) p₁ (Finset.mem_coe.2 h4.1) fun h5 => hne (by rw [h5])
  · exact Finset.card_image_of_injective _ (add_left_injective _)
  · intro p hp
    obtain ⟨p₀, h3, rfl⟩ := hK p hp
    obtain ⟨c1, c2, -, c4, -⟩ := kept_facts hQ (by linarith) hout h3
    refine shift hQ N hin hout c1 (c2.trans (by rw [hhalf]; nlinarith)) (by linarith) ?_ ?_ (by linarith)
    · rw [way_ps, abs_of_nonneg hs0]
      linarith
    · rw [way_lv]
      linarith
  · intro p hp
    obtain ⟨p₀, h3, rfl⟩ := hK p hp
    obtain ⟨-, c2, -, c4, -⟩ := kept_facts hQ (by linarith) hout h3
    rw [wpos_eq hQ, wlvl_eq hQ, Cut.ps, Cut.lv, pos_add, lvl_add, way_ps, way_lv, ← hhalf]
    have c2' := abs_le.1 c2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · exact fun z hz y hy hzy hp => ⟨hz, y, hy, hzy, Or.inl hp⟩
  · intro z hz y hy hzy hyi h3 h4
    rw [wpos_eq hQ, ← hhalf] at h3
    rw [wlvl_eq hQ] at h4
    exact ⟨hz, y, hy, hzy, Or.inr ⟨hyi, h3, h4⟩⟩
  · exact (ENNReal.toReal_mono hTf hvol).trans hTv
end
end Exchange
end E99Hoop
end
