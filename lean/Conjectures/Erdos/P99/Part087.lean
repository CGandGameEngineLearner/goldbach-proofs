import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part075
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part084
import Conjectures.Erdos.P99.Part085
import Conjectures.Erdos.P99.Part086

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

section -- E99Hoop.Wall.Repeat
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Rep
def pieceWall (X Λ : Set R2d) (T N : ℝ) : Set R2d := {p | (p ∈ X ∧ -T ≤ p 1 ∧ 1 ≤ p 0 ∧ p 0 < N - 1) ∨ (p ∈ Λ ∧ p 1 < -T)}
theorem isWall_pieceWall {X Λ : Set R2d} {T K N : ℝ} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hΛ : Sep Λ) (hT : 0 ≤ T) (hK : 1 ≤ K)
    (hl : ∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ Λ)) : IsWallBelow Λ (pieceWall X Λ T N) T := by
  have cross : ∀ p ∈ X, -T ≤ p 1 → 1 ≤ p 0 → p 0 < N - 1 → ∀ q ∈ Λ, q 1 < -T → 1 ≤ dist p q := by
    intro p hp p1 p2 p3 q hq q1
    by_contra hlt
    rw [not_le, dist_eq_norm] at hlt
    have h0 := (abs_coord_zero_le (p - q)).trans hlt.le
    have h1 := (abs_coord_one_le (p - q)).trans hlt.le
    rw [PiLp.sub_apply, abs_le] at h0 h1
    have hqX : q ∈ X := (hl q (by linarith) (by linarith) (by linarith) q1).2 hq
    have h2 := hs p hp q hqX (fun h => by rw [h] at p1; linarith)
    rw [dist_eq_norm] at h2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro p (⟨hp, p1, p2, p3⟩ | ⟨hp, p1⟩) q (⟨hq, q1, q2, q3⟩ | ⟨hq, q1⟩) hne
    · exact hs p hp q hq hne
    · exact cross p hp p1 p2 p3 q hq q1
    · rw [dist_comm]
      exact cross q hq q1 q2 q3 p hp p1
    · exact hΛ p hp q hq hne
  · rintro p (⟨hp, -⟩ | ⟨-, p1⟩)
    · exact hy p hp
    · linarith
  · intro p hp
    constructor
    · rintro (⟨-, p1, -⟩ | ⟨h, -⟩)
      · linarith
      · exact h
    · exact fun h => Or.inr ⟨h, hp⟩
theorem rampSum_mono {X Y : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hs' : Sep Y) (hy' : ∀ p ∈ Y, p 1 ≤ 0) {T K s N s' N' : ℝ}
    (h : ∀ p ∈ X, s ≤ p 0 → p 0 < s + N → -(T + K) ≤ p 1 → p ∈ Y ∧ s' ≤ p 0 ∧ p 0 < s' + N') : rampSum X T K s N ≤ rampSum Y T K s' N' := by
  rw [Rep.rampSum_eq hs hy, Rep.rampSum_eq hs' hy']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
  obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hs hy).1 hp
  obtain ⟨g1, g2, g3⟩ := h p h1 h2 h3 h4
  exact (mem_pts hs' hy').2 ⟨g1, g2, g3, h4⟩
theorem rampSum_trim {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K N : ℝ} (hD : 0 ≤ T + K) :
    rampSum X T K 0 N ≤ rampSum X T K 1 (N - 2) + 16 * (T + K + 1) := by
  classical
  have h1 := rampSum_le (T := T) (K := K) (s := 0) hs hy zero_le_one hD
  have h2 := rampSum_le (T := T) (K := K) (s := N - 1) hs hy zero_le_one hD
  have h3 : rampSum X T K 0 N ≤ rampSum X T K 1 (N - 2) + rampSum X T K 0 1 + rampSum X T K (N - 1) 1 := by
    rw [Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy, Rep.rampSum_eq hs hy]
    have nn : ∀ F : Finset R2d, 0 ≤ ∑ p ∈ F, ramp T K (-p 1) := fun F => Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _
    have un : ∀ F G : Finset R2d, ∑ p ∈ F ∪ G, ramp T K (-p 1) ≤ ∑ p ∈ F, ramp T K (-p 1) + ∑ p ∈ G, ramp T K (-p 1) := by
      intro F G
      rw [← Finset.sum_union_inter]
      linarith [nn (F ∩ G)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (pts X 1 (N - 2) (T + K) ∪ pts X 0 1 (T + K)) ∪ pts X (N - 1) 1 (T + K)) (fun p hp => ?_)
      fun p _ _ => ramp_nonneg _ _ _).trans ((un _ _).trans (add_le_add_left (un _ _) _))
    obtain ⟨g1, g2, g3, g4⟩ := (mem_pts hs hy).1 hp
    rw [Finset.mem_union, Finset.mem_union, mem_pts hs hy, mem_pts hs hy, mem_pts hs hy]
    rcases lt_or_ge (p 0) 1 with h5 | h5
    · exact Or.inl (Or.inr ⟨g1, g2, by linarith, g4⟩)
    · rcases lt_or_ge (p 0) (N - 1) with h6 | h6
      · exact Or.inl (Or.inl ⟨g1, h5, by linarith, g4⟩)
      · exact Or.inr ⟨g1, h6, by linarith, g4⟩
  linarith
theorem costLE_blocks {X Z : Set R2d} {τ₀ τ : ℝ} {o o' : R2d} {T K N Q c δ ε : ℝ} {t : ℕ → ℝ} {φ : ℕ → R2d → R2d} (hT : 0 ≤ T) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hQ : 0 ≤ Q) (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0)
    (hl : ∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ₀ o)) (hc : stretchCost X T K 0 N ≤ c * N)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    (h : Slid (unitLattice τ₀ o) (unitLattice τ o') (T + 5 + K) N (N + Q) δ ε t φ)
    (hZ : IsWallBelow (unitLattice τ o') Z (T + 5)) (hsub : slidY (pieceWall X (unitLattice τ₀ o) T N) (unitLattice τ o') T N t φ ⊆ Z) :
    CostLE (unitLattice τ o') Z (c + 56 * (δ + ε) + 162 / K + (436 + 14 * Q) * (T + K + 1) / N) := by
  have hK0 : 0 < K := by linarith
  have hN0 : 0 < N := by linarith
  have h3 := sqrt3_le
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hX₁ := isWall_pieceWall hs hy (sep_unitLattice τ₀ o) hT hK hl
  set X₁ := pieceWall X (unitLattice τ₀ o) T N with hX₁def
  set E := T + K + 1 with hE
  have hE1 : 1 ≤ E := by linarith
  set u := δ + ε with hu
  have hu0 : 0 ≤ u := by linarith
  set P := N + Q with hP
  have hP0 : 0 < P := by linarith
  have s1 : stretchCost X₁ T K 0 N ≤ c * N + 16 * E := by
    have a1 := rampSum_trim (T := T) (K := K) (N := N) hs hy (by linarith)
    have a2 : rampSum X T K 1 (N - 2) ≤ rampSum X₁ T K 0 N := by
      refine rampSum_mono hs hy hX₁.1 hX₁.2.1 fun p hp p1 p2 p3 => ⟨?_, by linarith, by linarith⟩
      rcases lt_or_ge (p 1) (-T) with h5 | h5
      · exact Or.inr ⟨(hl p (by linarith) (by linarith) p3 h5).1 hp, h5⟩
      · exact Or.inl ⟨hp, h5, p1, by linarith⟩
    rw [stretchCost_eq] at hc ⊢
    have a3 : √3 / 2 * (rampSum X T K 0 N) ≤ √3 / 2 * (rampSum X₁ T K 0 N + 16 * E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : √3 / 2 * (16 * E) ≤ 1 * (16 * E) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have s2 : stretchCost X₁ (T + 5) K 0 N ≤ c * N + 108 * (N / K) + 340 * E := by
    have a1 := (abs_le.1 (stretchChange_explicit (T := T) (K := K) (T' := T + 5) (K' := K) 0 hX₁ hT le_rfl (by linarith) hK hK hN0.le)).1
    have a2 : 54 * (N * (1 / K + 1 / K) + (T + K + (T + 5) + K + 1)) ≤ 108 * (N / K) + 324 * E := by
      have : 54 * (N * (1 / K + 1 / K)) = 108 * (N / K) := by ring
      linarith
    linarith
  set R := rampSum X₁ (T + 5) K 1 (N - 2) - 4 * (N + 1) * (K + 6) * (u / K) with hR
  set B := P * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * R with hB
  have s3 : B ≤ c * N + 108 * (N / K) + 56 * u * N + (436 + 6 * Q) * E := by
    have a1 := rampSum_trim (T := T + 5) (K := K) (N := N) hX₁.1 hX₁.2.1 (by linarith)
    have a2 : 4 * (N + 1) * (K + 6) * (u / K) ≤ 56 * u * N := by
      have b1 : 4 * (N + 1) * (K + 6) * (u / K) = 4 * (N + 1) * u * ((K + 6) / K) := by ring
      have b2 : (K + 6) / K ≤ 7 := by
        rw [div_le_iff₀ hK0]
        linarith
      rw [b1]
      calc 4 * (N + 1) * u * ((K + 6) / K) ≤ 4 * (N + 1) * u * 7 := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 56 * u * N := by nlinarith
    have a3 : Q * (√3 / 4 + (T + 5) + K / 2) ≤ Q * (6 * E) := mul_le_mul_of_nonneg_left (by linarith) hQ
    have a4 : rampSum X₁ (T + 5) K 0 N ≤ R + (96 * E + 56 * u * N) := by linarith
    have a5 : 0 ≤ 96 * E + 56 * u * N := by positivity
    have a6 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ √3 / 2 by positivity)
    have a7 : √3 / 2 * (96 * E + 56 * u * N) ≤ 1 * (96 * E + 56 * u * N) := mul_le_mul_of_nonneg_right (by linarith) a5
    rw [stretchCost_eq] at s2
    have a8 : B = N * (√3 / 4 + (T + 5) + K / 2) + Q * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * R := by rw [hB, hP]; ring
    rw [a8]
    linarith
  have s4 : -(8 * E) ≤ c := by
    have a1 := (le_stretchCost (T := T) (K := K) (s := 0) hs hy hN0.le hT hK0.le).trans hc
    by_contra h5
    rw [not_le] at h5
    have a2 : c * N < -(8 * E) * N := mul_lt_mul_of_pos_right h5 hN0
    nlinarith
  set c₁ := c + 56 * u + 108 / K + (436 + 14 * Q) * E / N with hc₁
  have s5 : B ≤ c₁ * P := by
    have a1 : (436 + 14 * Q) * E ≤ (436 + 14 * Q) * E / N * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : -(8 * E) * Q ≤ c * Q := mul_le_mul_of_nonneg_right s4 hQ
    have a3 : 108 * (N / K) ≤ 108 / K * P := by
      rw [show 108 * (N / K) = 108 / K * N by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : 56 * u * N ≤ 56 * u * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a5 : c₁ * P = c * N + c * Q + 56 * u * P + 108 / K * P + (436 + 14 * Q) * E / N * P := by rw [hc₁, hP]; ring
    rw [a5]
    linarith
  have hw := h.isWall hX₁ (sep_unitLattice τ o') (by linarith) hδ hε hδε hT hP0.le
  have s6 : ∀ M : ℕ, stretchCost Z (T + 5) K 0 (M * P) ≤ c₁ * (M * P) := by
    intro M
    refine (stretchCost_anti hZ.1 hZ.2.1 hsub _ _ _ _).trans ?_
    have a1 := h.blocks_le hX₁ (sep_unitLattice τ o') hδ hε hε1 hδε hT hP0 hN0.le hK0 le_rfl M
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ √3 / 2 by positivity)
    have a3 := mul_le_mul_of_nonneg_left s5 (Nat.cast_nonneg (α := ℝ) M)
    rw [stretchCost_eq]
    have a4 : (M : ℝ) * B = M * P * (√3 / 4 + (T + 5) + K / 2) - √3 / 2 * (M * R) := by rw [hB]; ring
    linarith
  have s7 := costLE_of_stretches (c := c₁) hZ (by linarith) le_rfl hK fun M => by
    refine ⟨0, (⌈M⌉₊ : ℝ) * P, ?_, s6 _⟩
    have a1 := Nat.le_ceil M
    have a2 : (⌈M⌉₊ : ℝ) * 1 ≤ ⌈M⌉₊ * P := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have e1 : c + 56 * u + 162 / K + (436 + 14 * Q) * E / N = c₁ + 54 / K := by rw [hc₁]; ring
  rw [e1]
  exact s7
theorem exists_delta {η : ℝ} (hη : 0 < η) : ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ (1 + ε) ^ 2 ≤ 1 + δ ^ 2 ∧ 56 * (δ + ε) ≤ η := by
  set δ := min 1 (η / 112) with hδ
  have h0 : 0 < δ := lt_min one_pos (by positivity)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ η / 112 := min_le_right _ _
  have h3 : δ ^ 2 ≤ δ := by nlinarith
  have h4 : 0 < δ ^ 2 := by positivity
  refine ⟨δ, δ ^ 2 / 4, h0, h1, by positivity, by linarith, ?_, by linarith⟩
  nlinarith
theorem exists_slid {τ₀ : ℝ} (hτ : GoodTilt τ₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (o : R2d) (δ D N : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ D → 0 ≤ N → ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r →
      ∃ (t : ℕ → ℝ) (φ : ℕ → R2d → R2d), Slid (unitLattice τ₀ o) (unitLattice τ 0) D N (N + (S + 4)) δ ε t φ := by
  obtain ⟨S, hS, hslide⟩ := slides_from hτ (half_pos hε)
  refine ⟨S, hS, fun o δ D N hδ hδ1 hD hN => ?_⟩
  have hW : 0 < N + D + S + 8 := by linarith
  refine ⟨ε / 2 / (N + D + S + 8), by positivity, fun τ hr => ?_⟩
  set P := N + (S + 4) with hP
  have hq : ∀ j : ℕ, ∃ q ∈ unitLattice τ 0, dist (!₂[(j : ℝ) * P, 0] : R2d) q ≤ 2 := fun j => by
    obtain ⟨q, hq, hz⟩ := exists_cell τ 0 !₂[(j : ℝ) * P, 0]
    exact ⟨q, hq, dist_of_mem_cell hz⟩
  choose q hqL hqd using hq
  have ht : ∀ j : ℕ, ∃ t : ℝ, (j * P + 2 ≤ t ∧ t ≤ j * P + 2 + S) ∧ ∃ l ∈ latVec τ₀, ‖(!₂[t, 0] : R2d) - (q j + !₂[0, δ] - o) - l‖ ≤ ε / 2 := fun j => by
    obtain ⟨t, h1, h2, h3⟩ := hslide (j * P + 2) (q j + !₂[0, δ] - o)
    exact ⟨t, ⟨h1, h2⟩, h3⟩
  choose t ht1 l hl hlt using ht
  refine ⟨t, fun j x => q j + rot (τ - τ₀) (x - o + l j), ?_, ?_, ?_, fun j => (ht1 j).1, fun j => ?_⟩
  · intro j p p'
    rw [dist_add_left, dist_rot, dist_add_right, dist_sub_right]
  · intro j p hp
    refine add_mem_unitLattice (hqL j) ?_
    have h1 : p - o + l j ∈ latVec τ₀ := add_mem (mem_unitLattice_iff_sub.1 hp) (hl j)
    obtain ⟨a, b, hab⟩ := h1
    rw [hab]
    refine ⟨a, b, ?_⟩
    rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, show τ₀ + (τ - τ₀) = τ by ring, show τ₀ + π / 3 + (τ - τ₀) = τ + π / 3 by ring]
  · intro j x x0 x1 x2 x3
    set g := (!₂[t j, 0] : R2d) - (q j + !₂[0, δ] - o) - l j with hg
    set v := x - o + l j with hv
    have e1 : q j + rot (τ - τ₀) v - x - !₂[t j, -δ] = (rot (τ - τ₀) v - v) - g := by
      have e2 : (!₂[t j, -δ] : R2d) = !₂[t j, 0] - !₂[0, δ] := by apply ext2 <;> simp
      rw [hg, hv, e2]
      abel
    have e3 : v = x + (!₂[t j, 0] - !₂[(j : ℝ) * P, 0]) + (!₂[(j : ℝ) * P, 0] - q j) - !₂[0, δ] - g := by
      rw [hg, hv]
      abel
    have n1 : ‖x‖ ≤ N + D := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [norm_sq_eq]
      nlinarith [mul_nonneg hN hD]
    have n2 : ‖(!₂[t j, 0] : R2d) - !₂[(j : ℝ) * P, 0]‖ ≤ S + 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      rw [norm_sq_eq]
      have := ht1 j
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    have n3 : ‖(!₂[(j : ℝ) * P, 0] : R2d) - q j‖ ≤ 2 := by
      rw [← dist_eq_norm]
      exact hqd j
    have n4 : ‖(!₂[0, δ] : R2d)‖ ≤ 1 := by
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      rw [norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    have n5 : ‖v‖ ≤ N + D + S + 8 := by
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _).trans ?_
      have := hlt j
      linarith
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have n6 : ‖rot (τ - τ₀) v - v‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      calc |τ - τ₀| * ‖v‖ ≤ ε / 2 / (N + D + S + 8) * (N + D + S + 8) := mul_le_mul hr n5 (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ hW.ne'
    have := hlt j
    linarith
  · have := (ht1 j).2
    rw [hP] at this ⊢
    linarith
end Rep
theorem repeatWall : RepeatWall := by
  intro τ₀ hτ
  refine ⟨162, fun η hη => ?_⟩
  obtain ⟨δ, ε, hδ, hδ1, hε, hε1, hδε, hη1⟩ := Rep.exists_delta hη
  obtain ⟨S, hS, hslid⟩ := Rep.exists_slid hτ hε hε1
  refine ⟨436 + 14 * (S + 4), by positivity, fun T K N c o X hT hK hN hs hy hl hc => ?_⟩
  obtain ⟨r, hr, h⟩ := hslid o δ (T + 5 + K) N hδ.le hδ1 (by linarith) (by linarith)
  refine ⟨r, hr, fun τ hτr => ?_⟩
  obtain ⟨t, φ, hsl⟩ := h τ hτr
  have hX₁ := Rep.isWall_pieceWall hs hy (sep_unitLattice τ₀ o) hT (by linarith) hl
  have hZ := hsl.isWall hX₁ (sep_unitLattice τ 0) (by linarith) hδ.le hε.le hδε hT (by linarith)
  refine ⟨_, ⟨0, _, Rep.costLE_blocks hT (by linarith) hN (by linarith) hs hy hl hc hδ.le hε.le hε1 hδε hsl hZ subset_rfl⟩, ?_⟩
  linarith
end
end E99Hoop
end

section -- E99Hoop.Limit.Classes
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.HoopLimit.exists_fitsAt_class {A : ℕ → Finset R2d} (L : HoopLimit A) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᵐ x, ∀ i, x ∈ L.E i → ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ →
      ∃ d, FitsAt A L.o σ ε d x s ∧ Near (fun n => radius (A n)) d (L.dir i) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [L.fits i] with x hx hxi
  obtain ⟨s₀, hs₀, h⟩ := hx hxi σ hσ ε hε
  refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
  obtain ⟨C, hC⟩ := h x s hs hss (by rw [dist_self]; linarith)
  classical
  let d : ℕ → ℝ := fun n => if hn : ∃ (θL : ℝ) (oL : R2d),
      Fits (unitLattice θL oL) (A n : Set R2d) (Metric.closedBall (L.o n + radius (A n) • x) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist θL (L.dir i n) ≤ C then hn.choose else 0
  have hd : ∀ᶠ n in atTop, ∃ oL : R2d,
      Fits (unitLattice (d n) oL) (A n : Set R2d) (Metric.closedBall (L.o n + radius (A n) • x) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist (d n) (L.dir i n) ≤ C := by
    filter_upwards [hC] with n hn
    simp only [d, dif_pos hn]
    exact hn.choose_spec
  exact ⟨d, hd.mono fun n ⟨oL, h1, _⟩ => ⟨oL, h1⟩, C, hd.mono fun n ⟨_, _, h2⟩ => h2⟩
end
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.HoopLimit.eq_of_near {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {d : ℕ → ℝ} {i j : L.ι}
    (hi : Near (fun n => radius (A n)) d (L.dir i)) (hj : Near (fun n => radius (A n)) d (L.dir j)) : i = j := by
  by_contra hij
  exact (hi.symm.trans (hA.radius_top.eventually_ge_atTop 0) hj).not_tendsto (L.far i j hij)
end
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.classesIso (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : ClassesIso := by
  intro A hA L
  have h := hA.limData L
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (fun n => radius (A n)) n := hA.radius_top.eventually_ge_atTop 0
  obtain ⟨σa, hσa, hnear⟩ := E99Hoop.Limit.exists_near D5
  have hε : (0 : ℝ) < 1 / 1000 := by norm_num
  obtain ⟨k, hk, hfit⟩ := h.exists_fitsAt D2 hσa hε
  have hpi := Real.pi_pos
  refine ⟨25 * π / k ^ 2, by positivity, fun x r hr hG => ?_⟩
  set M := L.μ.real (Metric.closedBall x (2 * r)) with hM
  obtain ⟨i₀⟩ : Nonempty L.ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := L.cover
    rw [Set.iUnion_of_empty, Set.sdiff_empty] at h1
    exact (Metric.measure_ball_pos volume (0 : R2d) one_pos).ne' h1
  by_cases hMr : k * r < M
  · refine ⟨i₀, ?_⟩
    have h1 : volume.real (Metric.ball x r \ L.E i₀) ≤ π * r ^ 2 := by
      rw [← Dens.volume_real_ball x hr.le]
      exact measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne
    refine h1.trans ?_
    have h2 : (k * r) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hMr.le 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi.le, sq_nonneg M]
  rw [not_lt] at hMr
  let T : Set R2d := {z | z ∈ Metric.ball x r ∧ ∃ t, 0 < t ∧ t ≤ r ∧ k * t ≤ L.μ.real (Metric.closedBall z t)}
  have hsub : ∀ z ∈ Metric.ball x r, ∀ t ≤ r, Metric.closedBall z t ⊆ Metric.closedBall x (2 * r) := fun z hz t ht =>
    Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.1 hz; linarith)
  have hT : volume T ≤ ENNReal.ofReal (25 * π / k ^ 2 * M ^ 2) := by
    refine Dens.area_heavy_le (R := r) hk ?_
    rintro z ⟨hz, t, ht0, htr, hm⟩
    exact ⟨t, ht0, htr, hsub z hz t htr, hm⟩
  obtain ⟨D, hD⟩ := hfit x (2 * r) (by linarith) hG (by have := mul_pos hk hr; linarith)
  have hcov : ∀ᵐ z, z ∈ Metric.ball (0 : R2d) 1 → ∃ i, z ∈ L.E i := by
    rw [ae_iff]
    refine measure_mono_null ?_ L.cover
    intro z hz
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_exists] at hz
    exact ⟨hz.1, by simpa using hz.2⟩
  have hgood : ∀ᵐ z, z ∈ Metric.ball x r \ T → ∃ i, z ∈ L.E i ∧ Near (fun n => radius (A n)) D (L.dir i) := by
    filter_upwards [hcov, L.exists_fitsAt_class hσa hε] with z h1 h2 hz
    obtain ⟨hzr, hzT⟩ := hz
    have hlight : ∀ t, 0 < t → t ≤ r → L.μ.real (Metric.closedBall z t) < k * t := by
      intro t ht0 htr
      by_contra hcon
      exact hzT ⟨hzr, t, ht0, htr, not_lt.1 hcon⟩
    have hzG : ∀ t ≤ r, Metric.closedBall z t ⊆ Metric.ball 0 1 := fun t ht => (hsub z hzr t ht).trans hG
    obtain ⟨i, hi⟩ := h1 (hzG r le_rfl (Metric.mem_closedBall_self hr.le))
    refine ⟨i, hi, ?_⟩
    have hhalf : ∀ m : ℕ, ∃ d, FitsAt A L.o σa (1 / 1000) d z (r / 2 ^ m) ∧ Near (fun n => radius (A n)) D d := by
      intro m
      induction m with
      | zero =>
        obtain ⟨d, hd⟩ := hfit z r hr (hzG r le_rfl) (hlight r hr le_rfl)
        refine ⟨d, by simpa using hd, ?_⟩
        exact hnear h hD hd hr (hsub z hzr r le_rfl) subset_rfl (by nlinarith) (by nlinarith)
      | succ m ih =>
        obtain ⟨d, hd, hDd⟩ := ih
        have h3 : 0 < r / 2 ^ (m + 1) := by positivity
        have h4 : r / 2 ^ (m + 1) ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
        have h5 : r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
        obtain ⟨d', hd'⟩ := hfit z _ h3 (hzG _ h4) (hlight _ h3 h4)
        refine ⟨d', hd', hDd.trans hR0 ?_⟩
        refine hnear h hd hd' h3 (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl ?_ (by nlinarith)
        rw [h5]
        nlinarith
    obtain ⟨s₀, hs₀, h6⟩ := h2 i hi
    obtain ⟨m, hm⟩ := exists_nat_gt (r / s₀)
    have h7 : 0 < r / 2 ^ m := by positivity
    have h8 : r / 2 ^ m ≤ s₀ := by
      have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hs₀).1 (hm.trans h9)
      linarith
    obtain ⟨d, hd, hDd⟩ := hhalf m
    obtain ⟨d', hd', hdi⟩ := h6 _ h7 h8
    exact (hDd.trans hR0 (hnear h hd hd' h7 subset_rfl subset_rfl (by nlinarith) (by nlinarith))).trans hR0 hdi
  obtain ⟨i, hi⟩ : ∃ i, ∀ᵐ z, z ∈ Metric.ball x r \ T → z ∈ L.E i := by
    by_cases hex : ∃ i, Near (fun n => radius (A n)) D (L.dir i)
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, hgood.mono fun z hz hz' => ?_⟩
      obtain ⟨j, hj, hj'⟩ := hz hz'
      rwa [L.eq_of_near hA hi hj']
    · refine ⟨i₀, hgood.mono fun z hz hz' => ?_⟩
      obtain ⟨j, -, hj'⟩ := hz hz'
      exact absurd ⟨j, hj'⟩ hex
  refine ⟨i, ?_⟩
  have h1 : volume (Metric.ball x r \ L.E i) ≤ volume T := by
    refine measure_mono_ae ?_
    filter_upwards [hi] with z hz
    intro hz'
    by_contra hzT
    exact hz'.2 (hz ⟨hz'.1, hzT⟩)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans hT)
end
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
end

section -- E99Hoop.Limit.Exists
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.HoopSeq.half_le_radius {A : ℕ → Finset R2d} (hA : HoopSeq A) (n : ℕ) : 1 / 2 ≤ radius (A n) := by
  obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
  have := h.one_le_diam
  rw [radius]
  linarith
end
namespace E99Hoop.Limit
noncomputable section
theorem LimData.comp {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} (h : LimData A o tri μ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : LimData (A ∘ φ) (o ∘ φ) (tri ∘ φ) μ where
  sep := fun n => h.sep (φ n)
  del := fun n => h.del (φ n)
  adm := fun n => h.adm (φ n)
  round := fun ε hε => hφ.tendsto_atTop.eventually (h.round ε hε)
  top := h.top.comp hφ.tendsto_atTop
  weak := fun f hf hfc => (h.weak f hf hfc).comp hφ.tendsto_atTop
theorem FitsAt.comp {A : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε : ℝ} {d : ℕ → ℝ} {y : R2d} {s : ℝ} (h : FitsAt A o σ ε d y s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : FitsAt (A ∘ φ) (o ∘ φ) σ ε (d ∘ φ) y s := hφ.tendsto_atTop.eventually h
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.HoopSeq.exists_limData {A : ℕ → Finset R2d} (hA : HoopSeq A) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (o : ℕ → R2d) (tri : ℕ → Finset (Finset R2d)) (μ : Measure R2d), IsFiniteMeasure μ ∧ LimData (A ∘ φ) o tri μ := by
  obtain ⟨o, tri, hdel, hadm, hEx, -, hround⟩ := hA.exists_round_tri
  have hR : ∀ n, 0 < radius (A n) := fun n => by linarith [hA.half_le_radius n]
  obtain ⟨φ, hφ, μ, hμ, hlim⟩ := exists_weak_limit tri (fun n T => (radius (A n))⁻¹ * exF T)
    (fun n T => (radius (A n))⁻¹ • (centroid T - o n)) (K := √3 / 4 * (2 * π + 4))
    (fun n T hT => mul_nonneg (inv_pos.2 (hR n)).le (hadm n T hT).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (hR n)]
      refine (hEx n).2.trans ?_
      have h1 := hA.half_le_radius n
      have h2 : (0 : ℝ) ≤ √3 / 4 := by positivity
      have h3 := mul_le_mul_of_nonneg_left (show 2 * π * radius (A n) + 2 ≤ radius (A n) * (2 * π + 4) by linarith) h2
      linarith)
    (by
      filter_upwards [hround 1 one_pos] with n hn T hT
      have h1 : convexHull ℝ (T : Set R2d) ⊆ convexHull ℝ (A n : Set R2d) := convexHull_mono (Finset.coe_subset.2 ((hdel n).triple T hT).1)
      have h2 := hn.2 (h1 (centroid_mem ((hdel n).triple T hT).2.1))
      rw [Metric.mem_closedBall, dist_eq_norm] at h2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR n).le, inv_mul_le_iff₀ (hR n)]
      linarith [hR n])
  refine ⟨φ, hφ, o ∘ φ, tri ∘ φ, μ, hμ, ?_⟩
  exact {
    sep := fun n => (hA.bare (φ n)).1
    del := fun n => hdel (φ n)
    adm := fun n => hadm (φ n)
    round := fun ε hε => hφ.tendsto_atTop.eventually (hround ε hε)
    top := hA.radius_top.comp hφ.tendsto_atTop
    weak := fun f hf hfc => (hlim f hf hfc).congr fun n => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Function.comp_apply, mul_assoc] }
end
namespace E99Hoop.Limit
noncomputable section
theorem LimData.exists_limit {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (h : LimData A o tri μ) (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HoopLimit (A ∘ φ)) := by
  classical
  obtain ⟨σa, hσa, hnear⟩ := exists_near D5
  obtain ⟨ϑ₀, hϑ₀, hfit⟩ := h.exists_fitsAt D2 hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense (R2d × ℝ)
  have : Countable Q := hQc.to_subtype
  let d : Q → ℕ → ℝ := fun q => if hq : ∃ d, FitsAt A o σa (1 / 1000) d q.1.1 q.1.2 then hq.choose else 0
  have hd : ∀ q : Q, Dens.Clean (Metric.ball (0 : R2d) 1) μ (ϑ₀ / 2) q.1.1 q.1.2 → FitsAt A o σa (1 / 1000) (d q) q.1.1 q.1.2 := by
    intro q hq
    have h1 : ∃ d, FitsAt A o σa (1 / 1000) d q.1.1 q.1.2 :=
      hfit _ _ hq.1 hq.2.1 (hq.2.2.trans_lt (by have := mul_pos hϑ₀ hq.1; linarith))
    simp only [d, dif_pos h1]
    exact h1.choose_spec
  obtain ⟨φ, hφ, hθ, hdich⟩ := exists_extraction (fun n => radius (A n)) d
  have h' := h.comp hφ
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (fun n => radius ((A ∘ φ) n)) n := h'.top.eventually_ge_atTop 0
  let S : Setoid Q := {
    r := fun q q' => Near (fun n => radius ((A ∘ φ) n)) (d q ∘ φ) (d q' ∘ φ)
    iseqv := ⟨fun q => Near.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans hR0 h2⟩ }
  obtain ⟨q₀, hq₀⟩ := hQ.nonempty
  let labQ : R2d → ℝ → Quotient S := fun y s => if hq : (y, s) ∈ Q then Quotient.mk S ⟨(y, s), hq⟩ else Quotient.mk S ⟨q₀, hq₀⟩
  have hlabQ : ∀ q : Q, labQ q.1.1 q.1.2 = Quotient.mk S q := fun q => by
    have h1 : (q.1.1, q.1.2) ∈ Q := q.2
    simp only [labQ, dif_pos h1]
  obtain ⟨lab, hcomp, hlab⟩ := Dens.exists_real_labels (G := Metric.ball (0 : R2d) 1) (m := μ) hϑ₀ Q hQ labQ (by
    rintro p hp p' hp' hc hc' h1 h2 ⟨w, hw⟩
    rw [hlabQ ⟨p, hp⟩, hlabQ ⟨p', hp'⟩]
    refine Quotient.sound (s := S) ?_
    have h0 := hc.1
    have h0' := hc'.1
    have h3 : p.2 ^ 2 ≤ (201 / 100 * p'.2) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    exact hnear h' ((hd ⟨p, hp⟩ hc).comp hφ) ((hd ⟨p', hp'⟩ hc').comp hφ) (by positivity)
      (hw.trans Set.inter_subset_left) (hw.trans Set.inter_subset_right) (by nlinarith) (by nlinarith))
  have hϑ : 0 < 49 / 100 * ϑ₀ := by positivity
  have hpart := Dens.classOf_isPartition (m := μ) Metric.isOpen_ball hϑ hcomp
  choose θ hθ using hθ
  obtain ⟨a, ha⟩ := exists_rim_density μ
  refine ⟨φ, hφ, ⟨{
    o := o ∘ φ
    tri := tri ∘ φ
    del := h'.del
    round := h'.round
    μ := μ
    fin := inferInstance
    weak := h'.weak
    ι := Quotient S
    countable := inferInstance
    E := Dens.classOf (Metric.ball (0 : R2d) 1) μ (49 / 100 * ϑ₀) lab
    meas := hpart.meas
    disj := hpart.disj
    sub := hpart.sub
    cover := hpart.cover
    dir := fun i => d i.out ∘ φ
    θ := fun i => θ i.out
    dir_lim := fun i => hθ i.out
    far := fun i j hij => (hdich i.out j.out).resolve_left fun hn => hij ?_
    fits := fun i => ?_
    a := a
    a_lim := ha }⟩⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := S) hn
  · filter_upwards [Dens.ae_mass_div_tendsto_zero μ] with x hx hxi σ hσ ε hε
    obtain ⟨δ, hδ, hxi⟩ := hxi
    obtain ⟨ϑ', hϑ', hfit'⟩ := h'.exists_fitsAt D2 (lt_min hσ hσa) (lt_min hε (show (0 : ℝ) < 1 / 1000 by norm_num))
    obtain ⟨ρ, hρ, hsmall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hx.eventually_lt_const (show 0 < ϑ' / 2 by linarith))
    have hρ : 0 < ρ := hρ
    have hm := lt_min hδ hρ
    refine ⟨min δ ρ / 2, by linarith, fun y s hs hs0 hxy => ?_⟩
    have hsδ : 5 / 4 * s < δ := by linarith [min_le_left δ ρ]
    have hsρ : 5 / 4 * s < ρ := by linarith [min_le_right δ ρ]
    have hsub : Metric.closedBall y s ⊆ Metric.closedBall x (5 / 4 * s) :=
      Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)
    have hmass : μ.real (Metric.closedBall y s) < ϑ' * s := by
      have h1 : μ.real (Metric.closedBall x (5 / 4 * s)) / (5 / 4 * s) < ϑ' / 2 := hsmall ⟨by linarith, hsρ⟩
      rw [div_lt_iff₀ (by linarith)] at h1
      have h2 := measureReal_mono (μ := μ) hsub
      have h3 := mul_pos hϑ' hs
      linarith
    obtain ⟨d', hd'⟩ := hfit' y s hs (hsub.trans (hxi _ (by linarith) hsδ).1.2.1) hmass
    obtain ⟨hcl, hli⟩ := hxi s hs (by linarith)
    obtain ⟨p, hpQ, hp1, hp2, hp3, hp4, hp5⟩ := hlab x s (hcl.weaken hϑ)
    have hdist : dist p.1 x ≤ s - p.2 := Dens.dist_le_of_closedBall_subset hp4.1.le hp3 hp1
    have hn1 : Near (fun n => radius ((A ∘ φ) n)) d' (d ⟨p, hpQ⟩ ∘ φ) := by
      refine hnear h' (w := x) (t := 3 / 4 * s) (hd'.weaken (min_le_right _ _) (min_le_right _ _)) ((hd ⟨p, hpQ⟩ hp4).comp hφ) (by linarith)
        (Metric.closedBall_subset_closedBall' (by linarith))
        (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)) (by nlinarith) ?_
      have := pow_le_pow_left₀ hp4.1.le hp3 2
      change 1 / 1000 * p.2 ^ 2 ≤ _
      nlinarith
    have hn2 : Near (fun n => radius ((A ∘ φ) n)) (d ⟨p, hpQ⟩ ∘ φ) (d i.out ∘ φ) := by
      refine Quotient.exact (s := S) ?_
      rw [Quotient.out_eq, ← hlabQ ⟨p, hpQ⟩, ← hp5, hli]
    obtain ⟨C, hC⟩ := hn1.trans hR0 hn2
    refine ⟨C, ?_⟩
    filter_upwards [hd'.weaken (min_le_left _ _) (min_le_left _ _), hC] with n h1 h2
    obtain ⟨oL, h1⟩ := h1
    exact ⟨d' n, oL, h1, h2⟩
end
end E99Hoop.Limit
noncomputable section
open E99Hoop.Limit
theorem E99Hoop.limitExists (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : LimitExists := by
  intro A hA
  obtain ⟨φ, hφ, o, tri, μ, hμ, h⟩ := hA.exists_limData
  obtain ⟨ψ, hψ, hL⟩ := h.exists_limit D2 D5
  exact ⟨φ ∘ ψ, hφ.comp hψ, hL⟩
end
namespace E99Hoop.Limit
noncomputable section
end
end E99Hoop.Limit
end

section -- E99Hoop.Price.CollarStatement
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
noncomputable section
def Collar : Prop :=
  ∀ (l a c κ : ℝ), 0 < l → a < c → 0 < κ → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0,
    ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι) (x : R2d) (φ ρ : ℝ), 0 < ρ →
      slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) ⊆ Metric.ball 0 1 →
      L.μ.real (slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) < ϑ * ρ →
      volume.real (slab x φ (l * ρ) (a * ρ) (c * ρ) \ L.E i) ≤ l * (c - a) * ρ ^ 2 →
      ∃ d : ℕ → ℝ, Limit.Near (fun n => radius (A n)) d (L.dir i) ∧
        ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (A n : Set R2d)
          (slab (L.o n + radius (A n) • x) φ (radius (A n) * (l * ρ)) (radius (A n) * (a * ρ)) (radius (A n) * (c * ρ))) σ (ε * (radius (A n) * ρ) ^ 2)
end
end E99Hoop.Price
end

section -- E99Hoop.Close.Main
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints)
namespace E99Hoop.Close
open E99Hoop.SecOne
theorem exists_cell_of_largeCell {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {o : R2d} {P : Finset ℂ}
    (hD : 80 ≤ Metric.diam (A : Set R2d)) (hP : LargeCell (1 / 10000) A o P) :
    ∃ X, IsCell A X ∧ P = Erdos99.cVerts X ∧
      Round A X o (Metric.diam (A : Set R2d) / 2) (1 / 10000 * (Metric.diam (A : Set R2d) / 2)) := by
  obtain ⟨hface, hext, hin, hout, -⟩ := hP
  have hb : Bornology.IsBounded (interior (convexHull ℝ (P : Set ℂ))) :=
    (P.finite_toSet.isCompact_convexHull ℝ).isBounded.subset interior_subset
  obtain ⟨X, hX, he, -⟩ := exists_cell_of_face h hface hb
  have hPX : P = Erdos99.cVerts X := by
    rw [cInterior_eq] at he
    exact corners_unique hext (inConvexPosition_iff.1 hX.2.1) (Erdos99Lean.face_nonempty hface) he
  refine ⟨X, hX, hPX, by positivity, by linarith, by linarith, by ring, ?_, ?_⟩
  · intro x hx
    rw [← Erdos99Lean.toC_mem_convexHull_iff, ← hPX]
    apply hin
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
    have h1 := Metric.mem_closedBall.1 hx
    linarith
  · intro x hx
    have h1 := Metric.mem_closedBall.1 (hout (Finset.mem_coe.2 hx))
    linarith
theorem isBareHoop_of_common {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {o : R2d} {P : Finset ℂ}
    (hD : 80 ≤ Metric.diam (A : Set R2d)) (hP : LargeCell (1 / 10000) A o P)
    (hz : ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P) : Erdos99Lean.IsBareHoop A := by
  obtain ⟨X, hX, rfl, hr⟩ := exists_cell_of_largeCell h hD hP
  obtain ⟨z, hzF, hzP⟩ := hz
  rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at hzP
  have hXF := subset_diamPoints h hX hr hzP hzF
  have hF := inConvexPosition_diamPoints h
  have h3 := three_le_F hX hXF
  have hcore := core_eq h hX hr hXF
  set F := diamPoints A with hFdef
  have hNe : NeZero F.card := ⟨by omega⟩
  set v : ZMod F.card → R2d := fun i => (polySucc F)^[i.val] z with hv
  have hmin := Erdos99Lean.polySucc_minimalPeriod hF h3 hzF
  have hnat : ∀ m : ℕ, v (m : ZMod F.card) = (polySucc F)^[m] z := by
    intro m
    simp only [hv]
    rw [ZMod.val_natCast]
    nth_rewrite 1 [← hmin]
    exact Function.iterate_mod_minimalPeriod_eq
  have hmem : ∀ i, v i ∈ F := fun i => Erdos99Lean.polySucc_iterate_mem hF h3 hzF _
  have hsucc : ∀ i, v (i + 1) = polySucc F (v i) := by
    intro i
    have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod F.card) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [h1, hnat, Function.iterate_succ_apply']
  have hside : ∀ i, IsSide F (v i) (v (i + 1)) := by
    intro i
    rw [hsucc]
    exact isSide_polySucc hF h3 (hmem i)
  have hsurj : ∀ x ∈ F, ∃ i, v i = x := by
    intro x hx
    obtain ⟨m, hm⟩ := Erdos99Lean.polySucc_cycle hF h3 hzF hx
    exact ⟨(m : ZMod F.card), by rw [hnat, hm]⟩
  refine ⟨lex_sep h, F.card, h3, v, ?_, fun i => Erdos99Lean.diamPoints_subset A (hmem i),
    fun i => dist_eq_one_of_isSide h hX hr hXF (hside i), ?_, ?_, ?_⟩
  · intro i j hij
    apply ZMod.val_injective
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (by rw [hmin]; exact ZMod.val_lt i))
      (Set.mem_Iio.2 (by rw [hmin]; exact ZMod.val_lt j)) hij
  · intro i p hp hp1 hp2
    exact strict_left h hX hr hXF (hside i) hp hp1 hp2
  · intro i
    exact ((Erdos99Lean.mem_diamPoints A (v i)).1 (hmem i)).2
  · intro p hp q hq hpq
    have hpF : p ∈ F := hcore ▸ (Erdos99Lean.mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqF : q ∈ F := hcore ▸ (Erdos99Lean.mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    rcases isSide_or_isSide h hX hr hXF hpF hqF hpq with h1 | h1
    · obtain ⟨i, rfl⟩ := hsurj p hpF
      exact ⟨i, Or.inl ⟨rfl, h1.succ_unique hF (hside i)⟩⟩
    · obtain ⟨i, rfl⟩ := hsurj q hqF
      exact ⟨i, Or.inr ⟨rfl, h1.succ_unique hF (hside i)⟩⟩
theorem hoopOfCommonCorner : HoopOfCommonCorner := by
  obtain ⟨N, hN⟩ := exists_diam_ge 80
  exact ⟨1 / 10000, by norm_num, N, fun n hn A hA o P hP hz => isBareHoop_of_common hA (hN n hn A hA.1.1) hP hz⟩
end E99Hoop.Close
end

section -- E99Hoop.SecOne.Saturation
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsLexMinimalOptimum core diamPoints edgesT mem_edgesT)
namespace E99Hoop.SecOne
theorem sat_step {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {δ κ c c₁ c₂ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hκ : κ ≤ δ / 100) (hc0 : 0 < c) (hc : c ≤ δ / 100) {o : R2d} (hr : RimRound A o κ c) (hD : 0 < Metric.diam (A : Set R2d))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {L : ℕ} (hL : 4 < L) :
    ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * (c₂ * Metric.diam (A : Set R2d)) ≤ 20000 * (Erdos99.tracks (core A)).card ∧
      ∃ err : ℝ, err ≤ ((L : ℝ) / (L - 4) - 1) * (edgesT A).card +
          rimM δ * (6 * tentLip δ * L / (Metric.diam (A : Set R2d) / 2) * (edgesT A).card) +
          (12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) +
            4 * ((Erdos99.tracks (core A)).filter (fun T => c₁ * Metric.diam (A : Set R2d) ≤ Erdos99.trackLength (core A) T ∧
              (Erdos99.trackLength (core A) T : ℝ) < c₂ * Metric.diam (A : Set R2d))).card + 163840 / (δ * c₂)) +
          3 * (Real.pi / c) + Bad.card * (13 * δ * Metric.diam (A : Set R2d) + 1 + Real.pi / c) ∧
        ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o (Metric.diam (A : Set R2d) / 2) δ j| ≤ err ∧
        innerW A o (Metric.diam (A : Set R2d) / 2) δ ≤ err ∧
        ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set R2d) / 2) δ j - rimW A o (Metric.diam (A : Set R2d) / 2) δ j| ≤ 2 * err := by
  set D := Metric.diam (A : Set R2d) with hDdef
  have hT := tentFacts hδ hδ1
  have hR : 0 < D / 2 := by positivity
  have hplace : ∀ p : R2d × R2d, p.1 ∈ core A → p.2 ∈ core A → ‖place o (D / 2) p‖ ≤ 1 + δ / 4 :=
    fun p h1 h2 => place_le_core hD hκ hδ hr h1 h2
  obtain ⟨Bad, hBad, hBc, E, hE, hEs, hcut⟩ := strips_cut h hn hDdef hD hδ hT hplace hc₁ hc₁₂
  have hL' : (0 : ℝ) < L - 4 := by
    have : (4 : ℝ) < L := by exact_mod_cast hL
    linarith
  have hθ : (1 : ℝ) ≤ (L : ℝ) / (L - 4) := by
    rw [le_div_iff₀ hL']
    linarith
  have hlam : 0 ≤ 6 * tentLip δ * L / (D / 2) * ((edgesT A).card : ℝ) := by
    have : 0 ≤ tentLip δ := by unfold tentLip; positivity
    positivity
  have h1 : ∀ j ∈ Finset.range (rimM δ), j ∉ Bad → rimF A o (D / 2) δ j + |rimNet A o (D / 2) δ j| ≤
      (L : ℝ) / (L - 4) * rimW A o (D / 2) δ j + 6 * tentLip δ * L / (D / 2) * ((edgesT A).card : ℝ) + E j +
        2 * rimLong A o (D / 2) δ c j := by
    intro j hj hjB
    obtain ⟨c1, c2⟩ := hcut j hj hjB
    have := le_of_two_cuts
      (sum_edgesT_eq h hn (cutFun o (D / 2) δ j (cutPos δ j)) (cutFun_revDart o (D / 2) δ j _))
      (sum_edgesT_eq h hn (cutFun o (D / 2) δ j (cutNeg δ j)) (cutFun_revDart o (D / 2) δ j _))
      (sum_edgesT_cutPos hT hD hδ hδ1 hκ hc hr j) (sum_edgesT_cutNeg hT hD hδ hδ1 hκ hc hr j)
      (sum_cells_cut h hn hT hδ hR hplace hL j (hT.cutPos_ne j)) (sum_cells_cut h hn hT hδ hR hplace hL j (hT.cutNeg_ne j))
      c1 c2
    linarith
  have h5 : ∑ j ∈ Bad, rimF A o (D / 2) δ j ≤ Bad.card * (13 * δ * D + 1 + Real.pi / c) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => rimF_le h hn hT hD hδ hκ hc0 hc hr j
  obtain ⟨r1, r2, r3⟩ := sat_algebra hBad (rimW_nonneg h hT o (D / 2)) (rimF_nonneg hT A o (D / 2)) hE (rimLong_nonneg hT A o (D / 2) c)
    (innerW_nonneg h hT o (D / 2)) hθ hlam h1 (sum_rimF_ge h hn hT hD hδ hκ hc0 hc hr) (sum_rimW_add_innerW_le h hn hT hplace)
    (sum_rimLong_le h hn hT hD hδ hκ hc0 hr) h5
  exact ⟨Bad, hBad, hBc, _, by linarith, r1, r2, r3⟩
noncomputable def scaleOf (ε x : ℝ) : ℝ := ε * x / 40000000
noncomputable def nextLen (ε x : ℝ) : ℝ := min x (ε / (640 * (rimM (scaleOf ε x) * tentLip (scaleOf ε x))))
noncomputable def ladder (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => nextLen ε (ladder ε i)
theorem scaleOf_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) : 0 < scaleOf ε x := by
  unfold scaleOf
  positivity
theorem tentLip_pos {δ : ℝ} (hδ : 0 < δ) : 0 < tentLip δ := by
  unfold tentLip
  positivity
theorem ladder_pos {ε : ℝ} (hε : 0 < ε) : ∀ i, 0 < ladder ε i
  | 0 => one_pos
  | i + 1 => by
    have h1 := ladder_pos hε i
    have h2 := scaleOf_pos hε h1
    have h3 : (0 : ℝ) < rimM (scaleOf ε (ladder ε i)) := by exact_mod_cast rimM_pos h2
    have h4 := tentLip_pos h2
    exact lt_min h1 (by positivity)
theorem ladder_antitone (ε : ℝ) : Antitone (ladder ε) := antitone_nat_of_succ_le fun _ => min_le_left _ _
theorem ladder_le_one (ε : ℝ) (i : ℕ) : ladder ε i ≤ 1 := ladder_antitone ε (Nat.zero_le i)
theorem ladder_succ_le (ε : ℝ) (i : ℕ) :
    ladder ε (i + 1) ≤ ε / (640 * (rimM (scaleOf ε (ladder ε i)) * tentLip (scaleOf ε (ladder ε i)))) := min_le_right _ _
noncomputable def constErr (δ c c₂ : ℝ) (L : ℕ) : ℝ :=
  rimM δ * (6 * tentLip δ * L * 7) + 163840 / (δ * c₂) + 3 * (Real.pi / c) + 200000 / c₂ * (1 + Real.pi / c)
theorem err_le {ε D q t mid B δ c c₂ c₁ M K : ℝ} {L : ℕ} (hε : 0 < ε) (hD : 0 < D) (hq0 : 0 ≤ q) (hq : q ≤ Real.pi * D) (ht : t ≤ 3 * q)
    (hmid : mid ≤ ε / 64 * D) (hB0 : 0 ≤ B) (hB : B * (c₂ * D) ≤ 20000 * t) (hc₂ : 0 < c₂) (hδ : δ = ε * c₂ / 40000000) (hc : 0 < c)
    (hM : 0 < M) (hK : 0 < K) (hc₁ : c₁ ≤ ε / (640 * (M * K))) (hL : 202 / ε ≤ (L : ℝ) - 4)
    (hbig : M * (6 * K * L * 7) + 163840 / (δ * c₂) + 3 * (Real.pi / c) + 200000 / c₂ * (1 + Real.pi / c) ≤ ε / 8 * D) :
    ((L : ℝ) / (L - 4) - 1) * q + M * (6 * K * L / (D / 2) * q) + (12 * q * (M * K * c₁) + 4 * mid + 163840 / (δ * c₂)) +
      3 * (Real.pi / c) + B * (13 * δ * D + 1 + Real.pi / c) ≤ ε / 2 * D := by
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hqD : q ≤ 3.15 * D := hq.trans (mul_le_mul_of_nonneg_right hπ.le hD.le)
  have hL0 : 0 < (L : ℝ) - 4 := lt_of_lt_of_le (by positivity) hL
  have hL1 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have a1 : ((L : ℝ) / (L - 4) - 1) * q ≤ ε / 16 * D := by
    have e : (L : ℝ) / (L - 4) - 1 = 4 / (L - 4) := by field_simp; ring
    have e2 : 4 / ((L : ℝ) - 4) ≤ 4 * ε / 202 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]
      rw [div_le_iff₀ hε] at hL
      nlinarith
    rw [e]
    calc 4 / ((L : ℝ) - 4) * q ≤ 4 * ε / 202 * (3.15 * D) := mul_le_mul e2 hqD hq0 (by positivity)
      _ ≤ ε / 16 * D := by nlinarith [mul_pos hε hD]
  have a2 : M * (6 * K * L / (D / 2) * q) ≤ M * (6 * K * L * 7) := by
    have e : 6 * K * L / (D / 2) * q = 6 * K * L * (2 * q / D) := by field_simp
    rw [e]
    have e2 : 2 * q / D ≤ 7 := by
      rw [div_le_iff₀ hD]
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hM.le
  have a3 : 12 * q * (M * K * c₁) ≤ ε / 16 * D := by
    have hMK : 0 < M * K := mul_pos hM hK
    have e1 : M * K * c₁ ≤ ε / 640 := by
      calc M * K * c₁ ≤ M * K * (ε / (640 * (M * K))) := mul_le_mul_of_nonneg_left hc₁ hMK.le
        _ = ε / 640 := by field_simp
    calc 12 * q * (M * K * c₁) ≤ 12 * q * (ε / 640) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 12 * (3.15 * D) * (ε / 640) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ ≤ ε / 16 * D := by nlinarith [mul_pos hε hD]
  have hB' : B ≤ 200000 / c₂ := by
    rw [le_div_iff₀ hc₂]
    have : B * c₂ * D ≤ 200000 * D := by nlinarith
    exact le_of_mul_le_mul_right this hD
  have a4 : B * (13 * δ * D) ≤ ε / 8 * D := by
    have e1 : B * (13 * δ * D) ≤ 200000 / c₂ * (13 * δ * D) := by
      apply mul_le_mul_of_nonneg_right hB'
      rw [hδ]
      positivity
    have e2 : 200000 / c₂ * (13 * δ * D) = 200000 * 13 / 40000000 * (ε * D) := by
      rw [hδ]
      field_simp
    have := mul_pos hε hD
    linarith
  have a5 : B * (1 + Real.pi / c) ≤ 200000 / c₂ * (1 + Real.pi / c) := mul_le_mul_of_nonneg_right hB' (by positivity)
  have a6 : B * (13 * δ * D + 1 + Real.pi / c) = B * (13 * δ * D) + B * (1 + Real.pi / c) := by ring
  have := mul_pos hε hD
  rw [a6]
  linarith
theorem saturation {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Δ : Finset ℝ, ∃ κ > 0, ∃ c > 0, (∀ δ ∈ Δ, 0 < δ ∧ δ ≤ ε / 1000 ∧ κ ≤ δ / 100 ∧ c ≤ δ / 100) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsLexMinimalOptimum n A → ∃ o : R2d, RimRound A o κ c ∧
        ∃ δ ∈ Δ, ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * δ ≤ ε ∧
          ∑ j ∈ Finset.range (rimM δ), |rimF A o (Metric.diam (A : Set R2d) / 2) δ j - rimW A o (Metric.diam (A : Set R2d) / 2) δ j| ≤
            ε * Metric.diam (A : Set R2d) ∧
          innerW A o (Metric.diam (A : Set R2d) / 2) δ ≤ ε * Metric.diam (A : Set R2d) ∧
          ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o (Metric.diam (A : Set R2d) / 2) δ j| ≤ ε * Metric.diam (A : Set R2d) := by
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
  obtain ⟨c₀, hc₀, N₁, hN₁⟩ := exists_rimRound (κ := d J / 100) (by have := hd0 J; positivity) (by have := hd1 J; linarith)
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
  obtain ⟨o, hr₀⟩ := hN₁ n hn1 A h
  have hr := hr₀.mono (min_le_left c₀ (d J / 100))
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
  refine ⟨o, hr, d i, Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), Bad, hBad, ?_, by linarith, by linarith, by linarith⟩
  have h1 : (Bad.card : ℝ) * a i ≤ 200000 := by
    have : (Bad.card : ℝ) * a i * D ≤ 200000 * D := by
      have := Real.pi_lt_d2
      nlinarith
    exact le_of_mul_le_mul_right this hD0
  calc (Bad.card : ℝ) * d i = (Bad.card * a i) * (ε / 40000000) := by show (Bad.card : ℝ) * (ε * a i / 40000000) = _; ring
    _ ≤ 200000 * (ε / 40000000) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε := by linarith
end E99Hoop.SecOne
end

section -- E99Hoop.Cut.Good
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem lvl_sub (z₀ : R2d) (φ : ℝ) (z w : R2d) : lvl z₀ φ z - lvl z₀ φ w = inner ℝ (z - w) (e (φ + π / 2)) := by
  rw [lvl, lvl, ← inner_sub_left, sub_sub_sub_cancel_right]
theorem pos_sub (z₀ : R2d) (φ : ℝ) (z w : R2d) : pos z₀ φ z - pos z₀ φ w = inner ℝ (z - w) (e φ) := by
  rw [pos, pos, ← inner_sub_left, sub_sub_sub_cancel_right]
theorem abs_lvl_sub_le (z₀ : R2d) (φ : ℝ) (z w : R2d) : |lvl z₀ φ z - lvl z₀ φ w| ≤ dist z w := by
  rw [lvl_sub, dist_eq_norm]
  simpa using abs_real_inner_le_norm (z - w) (e (φ + π / 2))
theorem abs_pos_sub_le (z₀ : R2d) (φ : ℝ) (z w : R2d) : |pos z₀ φ z - pos z₀ φ w| ≤ dist z w := by
  rw [pos_sub, dist_eq_norm]
  simpa using abs_real_inner_le_norm (z - w) (e φ)
theorem lvl_add (z₀ : R2d) (φ : ℝ) (z v : R2d) : lvl z₀ φ (z + v) = lvl z₀ φ z + inner ℝ v (e (φ + π / 2)) := by
  rw [← sub_eq_iff_eq_add', lvl_sub, add_sub_cancel_left]
theorem pos_add (z₀ : R2d) (φ : ℝ) (z v : R2d) : pos z₀ φ (z + v) = pos z₀ φ z + inner ℝ v (e φ) := by
  rw [← sub_eq_iff_eq_add', pos_sub, add_sub_cancel_left]
theorem dist_sq_pos_lvl (z₀ : R2d) (φ : ℝ) (z w : R2d) :
    dist z w ^ 2 = (pos z₀ φ z - pos z₀ φ w) ^ 2 + (lvl z₀ φ z - lvl z₀ φ w) ^ 2 := by
  rw [lvl_sub, pos_sub, dist_sq_eq, inner_eq, inner_eq]
  simp only [e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.sub_apply]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (-((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2)) * h
theorem continuous_lvl (z₀ : R2d) (φ : ℝ) : Continuous (lvl z₀ φ) := by
  unfold lvl
  fun_prop
theorem continuous_pos (z₀ : R2d) (φ : ℝ) : Continuous (pos z₀ φ) := by
  unfold pos
  fun_prop
theorem card_sep_rect_le {S : Finset R2d} (hS : Sep (S : Set R2d)) (z₀ : R2d) (φ : ℝ) {p₀ l₀ A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h : ∀ z ∈ S, |pos z₀ φ z - p₀| ≤ A ∧ |lvl z₀ φ z - l₀| ≤ H) : (S.card : ℝ) ≤ (4 * A + 3) * (4 * H + 3) := by
  classical
  set f : R2d → ℤ × ℤ := fun z => (⌊2 * (pos z₀ φ z - p₀)⌋, ⌊2 * (lvl z₀ φ z - l₀)⌋) with hf
  have hfl : ∀ {u v : ℝ}, ⌊2 * u⌋ = ⌊2 * v⌋ → (u - v) ^ 2 ≤ 1 / 4 := by
    intro u v huv
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor huv
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    nlinarith
  have hbox : ∀ {u K : ℝ}, 0 ≤ K → |u| ≤ K → ⌊2 * u⌋ ∈ Finset.Icc (-⌈2 * K⌉) ⌊2 * K⌋ := by
    intro u K _ hu
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.floor_le_floor (by linarith)⟩
    rw [← Int.floor_neg]
    exact Int.floor_le_floor (by linarith)
  have hcard : ∀ {K : ℝ}, 0 ≤ K → ((Finset.Icc (-⌈2 * K⌉) ⌊2 * K⌋).card : ℝ) ≤ 4 * K + 3 := by
    intro K hK
    rw [Int.card_Icc]
    have h1 : 0 ≤ ⌊2 * K⌋ := Int.floor_nonneg.2 (by linarith)
    have h2 : 0 ≤ ⌈2 * K⌉ := Int.ceil_nonneg (by linarith)
    have h3 : (((⌊2 * K⌋ + 1 - -⌈2 * K⌉).toNat : ℤ) : ℝ) = (⌊2 * K⌋ : ℝ) + 1 + (⌈2 * K⌉ : ℝ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      ring
    have h4 : (((⌊2 * K⌋ + 1 - -⌈2 * K⌉).toNat : ℕ) : ℝ) = (⌊2 * K⌋ : ℝ) + 1 + (⌈2 * K⌉ : ℝ) := by exact_mod_cast h3
    rw [h4]
    linarith [Int.floor_le (2 * K), Int.ceil_lt_add_one (2 * K)]
  have hle : S.card ≤ ((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋) ×ˢ (Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋)).card := by
    refine Finset.card_le_card_of_injOn f (fun z hz => ?_) (fun z hz w hw hzw => ?_)
    · obtain ⟨h1, h2⟩ := h z hz
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hbox hA h1, hbox hH h2⟩)
    · have h1 := hfl (congrArg Prod.fst hzw)
      have h2 := hfl (congrArg Prod.snd hzw)
      refine hS.eq_of_dist_lt hz hw ?_
      have h3 := dist_sq_pos_lvl z₀ φ z w
      have h4 : dist z w ^ 2 < 1 := by
        rw [h3]
        have e1 : pos z₀ φ z - p₀ - (pos z₀ φ w - p₀) = pos z₀ φ z - pos z₀ φ w := by ring
        have e2 : lvl z₀ φ z - l₀ - (lvl z₀ φ w - l₀) = lvl z₀ φ z - lvl z₀ φ w := by ring
        rw [e1] at h1
        rw [e2] at h2
        linarith
      exact (sq_lt_one_iff₀ dist_nonneg).1 h4
  calc (S.card : ℝ) ≤ (((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋) ×ˢ (Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋)).card : ℝ) := by exact_mod_cast hle
    _ = ((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋).card : ℝ) * ((Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋).card : ℝ) := by
        rw [Finset.card_product]
        push_cast
        ring
    _ ≤ (4 * A + 3) * (4 * H + 3) := mul_le_mul (hcard hA) (hcard hH) (by positivity) (by positivity)
theorem card_ball_le {S : Finset R2d} (hS : Sep (S : Set R2d)) {b : R2d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ S, dist z b ≤ r) :
    (S.card : ℝ) ≤ (4 * r + 3) * (4 * r + 3) :=
  card_sep_rect_le hS b 0 (p₀ := pos b 0 b) (l₀ := lvl b 0 b) hr hr
    fun z hz => ⟨(abs_pos_sub_le _ _ _ _).trans (h z hz), (abs_lvl_sub_le _ _ _ _).trans (h z hz)⟩
theorem card_near_le {S B : Finset R2d} (hS : Sep (S : Set R2d)) {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ S, ∃ b ∈ B, dist z b ≤ r) :
    (S.card : ℝ) ≤ (4 * r + 3) * (4 * r + 3) * B.card := by
  classical
  have h1 : S ⊆ B.biUnion fun b => S.filter fun z => dist z b ≤ r := by
    intro z hz
    obtain ⟨b, hb, hd⟩ := h z hz
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨hz, hd⟩⟩
  have h2 : (S.card : ℝ) ≤ ∑ b ∈ B, ((S.filter fun z => dist z b ≤ r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  refine h2.trans ?_
  rw [mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  exact card_ball_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) hr fun z hz => (Finset.mem_filter.1 hz).2
namespace Cut
variable {Q : Cut} {Y B : Finset R2d} {𝒯 : Finset (Finset R2d)}
structure Good (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) : Prop where
  site : a ∈ Q.lat
  mat : Match Y Q.θ a Q.σ
  adm : ∀ T ∈ 𝒯, ∀ t ∈ T, dist t a ≤ 3 → AdmissibleF T
structure GoodLevel (Q : Cut) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (B : Finset R2d) : Prop where
  sep : Sep (Y : Set R2d)
  del : IsDelaunay Y 𝒯
  len : 1 ≤ Q.ℓ
  σ0 : 0 ≤ Q.σ
  σ1 : Q.σ ≤ 1 / 100
  clean : CleanOn 𝒯 (slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) (Q.c - 20) (Q.c + 20))
  good : ∀ a ∈ Q.lat, |Q.lv a - Q.c| ≤ 13 → |Q.ps a| ≤ Q.ℓ / 2 + 5 → a ∉ B → Q.Good Y 𝒯 a
theorem partner_unique {p x a : R2d} (hσ : Q.σ ≤ 1 / 100) (hx : x ∈ Q.lat) (ha : a ∈ Q.lat) (h1 : dist p x ≤ Q.σ) (h2 : dist p a ≤ Q.σ) :
    x = a := by
  refine (sep_unitLattice Q.θ Q.o).eq_of_dist_lt hx ha ?_
  have := dist_triangle_left x a p
  linarith
theorem above_iff {p a : R2d} (hσ : Q.σ ≤ 1 / 100) (ha : a ∈ Q.lat) (h : dist p a ≤ Q.σ) : Q.Above p ↔ Q.c < Q.lv a := by
  constructor
  · rintro (h1 | ⟨x, hx, h1, h2⟩)
    · have := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p a)).2
      change lvl Q.z₀ Q.φ p - _ ≤ _ at this
      have h1' : Q.c + 3 < lvl Q.z₀ Q.φ p := h1
      change Q.c < lvl Q.z₀ Q.φ a
      linarith
    · rwa [← partner_unique hσ hx ha h1 h]
  · exact fun h1 => Or.inr ⟨a, ha, h, h1⟩
theorem Above.lv_gt {p : R2d} (hσ : Q.σ ≤ 1 / 100) (h : Q.Above p) : Q.c - 1 / 100 < Q.lv p := by
  rcases h with h | ⟨x, -, h1, h2⟩
  · linarith
  · have := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p x)).1
    change _ ≤ lvl Q.z₀ Q.φ p - _ at this
    change Q.c < lvl Q.z₀ Q.φ x at h2
    change Q.c - 1 / 100 < lvl Q.z₀ Q.φ p
    linarith
theorem lv_le_of_not_above {p : R2d} (h : ¬ Q.Above p) : Q.lv p ≤ Q.c + 3 := by
  by_contra h1
  exact h (Or.inl (not_le.1 h1))
theorem mem_up {T : Finset R2d} : T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ centroid T ∈ Q.column ∧ ∃ p ∈ T, Q.Above p := by
  classical
  exact Finset.mem_filter
theorem up_subset : Q.up 𝒯 ⊆ 𝒯 := fun _ hT => (mem_up.1 hT).1
theorem mem_lowEdges {x : R2d × R2d} : x ∈ Q.lowEdges 𝒯 ↔ x ∈ bdry (Q.up 𝒯) ∧ ¬ Q.Above x.1 ∧ ¬ Q.Above x.2 := by
  classical
  exact Finset.mem_filter
theorem centroid_mem {T : Finset R2d} (h : T.card = 3) : centroid T ∈ hull T := by
  have h1 : centroid T = ∑ t ∈ T, (1 / 3 : ℝ) • t := by rw [centroid, Finset.smul_sum]
  rw [h1]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) ?_ fun t ht => subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
  rw [Finset.sum_const, h]
  norm_num
theorem Good.partner {a : R2d} (h : Q.Good Y 𝒯 a) : ∃ y ∈ Y, dist y a ≤ Q.σ :=
  h.mat.point a (self_mem_unitLattice _ _) (by rw [dist_self]; norm_num)
theorem Good.tri {a y : R2d} (h : Q.Good Y 𝒯 a) (hd : IsDelaunay Y 𝒯) (hya : dist y a ≤ Q.σ) {T : Finset R2d} (hT : T ∈ 𝒯) (hyT : y ∈ T) :
    AdmissibleF T ∧ ∃ k : ℕ, k < 6 ∧ ∃ p q, TriOf T y p q ∧ dist p (nbr Q.θ a k) ≤ Q.σ ∧ dist q (nbr Q.θ a (k + 1)) ≤ Q.σ := by
  have hA := h.adm T hT y hyT (by linarith [h.mat.small])
  exact ⟨hA, (hd.dtri hT).triangle_at_site h.mat hya hyT hA⟩
theorem Good.six {a y : R2d} (h : Q.Good Y 𝒯 a) (hd : IsDelaunay Y 𝒯) (hy : y ∈ Y) (hya : dist y a ≤ Q.σ) (k : ℕ) :
    ∃ T ∈ 𝒯, AdmissibleF T ∧ ∃ p q, TriOf T y p q ∧ dist p (nbr Q.θ a k) ≤ Q.σ ∧ dist q (nbr Q.θ a (k + 1)) ≤ Q.σ := by
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := hd.six_triangles h.mat hy hya
    (fun T hT hyT => h.adm T hT y hyT (by linarith [h.mat.small])) k
  exact ⟨T, hT, h.adm T hT y h1.ha (by linarith [h.mat.small]), p, q, h1, h2, h3⟩
theorem Good.nbr_mem {a : R2d} (h : Q.Good Y 𝒯 a) (k : ℕ) : nbr Q.θ a k ∈ Q.lat := by
  have h1 := E99Hoop.nbr_mem Q.θ a k
  rwa [unitLattice_eq_of_mem h.site] at h1
theorem GoodLevel.near (h : Q.GoodLevel Y 𝒯 B) {y : R2d} (hy : y ∈ Y) (h1 : |Q.lv y - Q.c| ≤ 11) (h2 : |Q.ps y| ≤ Q.ℓ / 2 + 3) :
    (∃ a, Q.Good Y 𝒯 a ∧ a ∉ B ∧ dist y a ≤ Q.σ) ∨ ∃ b ∈ B, dist y b ≤ 2 := by
  have key : ∀ x ∈ Q.lat, dist y x ≤ 1 + 1 / 100 → x ∉ B → Q.Good Y 𝒯 x := by
    intro x hx hd hB
    have k1 := abs_lvl_sub_le Q.z₀ Q.φ x y
    have k2 := abs_pos_sub_le Q.z₀ Q.φ x y
    rw [dist_comm] at k1 k2
    refine h.good x hx ?_ ?_ hB
    · have := abs_sub_le (Q.lv x) (Q.lv y) Q.c
      change |lvl Q.z₀ Q.φ x - lvl Q.z₀ Q.φ y| ≤ _ at k1
      change |lvl Q.z₀ Q.φ x - lvl Q.z₀ Q.φ y| + _ ≥ _ at this
      linarith
    · have := abs_sub_abs_le_abs_sub (Q.ps x) (Q.ps y)
      change |pos Q.z₀ Q.φ x - pos Q.z₀ Q.φ y| ≤ _ at k2
      change _ ≤ |pos Q.z₀ Q.φ x - pos Q.z₀ Q.φ y| at this
      linarith
  obtain ⟨s, hs, hd⟩ := unitLattice_cover Q.θ Q.o y
  by_cases hsB : s ∈ B
  · exact Or.inr ⟨s, hsB, by linarith⟩
  have hgs := key s hs (by linarith) hsB
  obtain ⟨x, hx, hdx⟩ := hgs.mat.site y hy (by linarith)
  rw [unitLattice_eq_of_mem hgs.site] at hx
  have hσ := h.σ1
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨x, hxB, by linarith⟩
  · exact Or.inl ⟨x, key x hx (by linarith) hxB, hxB, hdx⟩
theorem corner_near {T : Finset R2d} (hσ : Q.σ ≤ 1 / 100) (hd : IsDelaunay Y 𝒯) (hT : T ∈ Q.up 𝒯) {v : R2d} (hv : v ∈ T) (hnv : ¬ Q.Above v) :
    v ∈ Y ∧ Q.c - 2.01 ≤ Q.lv v ∧ Q.lv v ≤ Q.c + 3 ∧ |Q.ps v| ≤ Q.ℓ / 2 + 2 := by
  obtain ⟨hT, hA, hc, p, hp, hpa⟩ := mem_up.1 hT
  refine ⟨(hd.triple T hT).1 hv, ?_, lv_le_of_not_above hnv, ?_⟩
  · have h1 := hpa.lv_gt hσ
    have h2 := hA.dist_le_two hp hv
    have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p v)).2
    change Q.lv p - Q.lv v ≤ _ at h3
    linarith
  · have h2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) (centroid_mem (hd.triple T hT).2.1)
    have h3 := abs_pos_sub_le Q.z₀ Q.φ v (centroid T)
    change |Q.ps v - Q.ps (centroid T)| ≤ _ at h3
    have h4 := abs_sub_abs_le_abs_sub (Q.ps v) (Q.ps (centroid T))
    have h5 : |Q.ps (centroid T)| ≤ Q.ℓ / 2 := hc
    linarith
theorem GoodLevel.corner (h : Q.GoodLevel Y 𝒯 B) {T : Finset R2d} (hT : T ∈ Q.up 𝒯) {v : R2d} (hv : v ∈ T) (hnv : ¬ Q.Above v) :
    (∃ a, Q.Good Y 𝒯 a ∧ a ∉ B ∧ dist v a ≤ Q.σ ∧ Q.lv a ≤ Q.c) ∨ ∃ b ∈ B, dist v b ≤ 2 := by
  obtain ⟨hy, h1, h2, h3⟩ := corner_near h.σ1 h.del hT hv hnv
  rcases h.near hy (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) with ⟨a, ha, hB, hd⟩ | hb
  · exact Or.inl ⟨a, ha, hB, hd, not_lt.1 fun hlt => hnv ((above_iff h.σ1 ha.site hd).2 hlt)⟩
  · exact Or.inr hb
theorem GoodLevel.lv_near (h : Q.GoodLevel Y 𝒯 B) {T : Finset R2d} (hT : T ∈ Q.up 𝒯) {v : R2d} (hv : v ∈ T) (hnv : ¬ Q.Above v)
    {x : R2d} (hx : x ∈ hull T) : |Q.lv x - Q.c| ≤ 6 ∧ |Q.ps x| ≤ Q.ℓ / 2 + 4 := by
  obtain ⟨-, h1, h2, h3⟩ := corner_near h.σ1 h.del hT hv hnv
  have h4 := (mem_up.1 hT).2.1.dist_le_two_of_mem hx (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
  have h5 := abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ x v)
  have h6 := abs_pos_sub_le Q.z₀ Q.φ x v
  have h7 := abs_sub_abs_le_abs_sub (Q.ps x) (Q.ps v)
  change _ ≤ Q.lv x - Q.lv v ∧ Q.lv x - Q.lv v ≤ _ at h5
  change |Q.ps x - Q.ps v| ≤ _ at h6
  exact ⟨abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩, by linarith⟩
end Cut
end
end E99Hoop
end

section -- E99Hoop.Exchange.WindowSetup
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
def wpos (A : Finset R2d) (o : R2d) (x : ℝ) (z : R2d) : ℝ := pos (o + radius A • e x) (x - π / 2) z
def wlvl (A : Finset R2d) (o : R2d) (x : ℝ) (z : R2d) : ℝ := lvl (o + radius A • e x) (x - π / 2) z
def CollarSmall : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ x : ℝ, x ∈ L.K i → ∀ κ > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
    ∃ (θl : ℝ) (ol : R2d), Fits (unitLattice θl ol) (A n : Set R2d) (slab (L.o n + radius (A n) • e x) (x - π / 2) (3 / 5 * (radius (A n) * ρ))
        (-(3 * h * (radius (A n) * ρ))) (-(h / 2 * (radius (A n) * ρ)))) κ (κ * (radius (A n) * ρ) ^ 2) ∧
      radius (A n) * ρ * tiltDist θl (L.dir i n) ≤ κ
def WindowChoice : Prop :=
  ∀ (μ : Measure R2d) [IsFiniteMeasure μ] (a : ℝ → ℝ), (∀ᵐ x : ℝ, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a x))) →
    IntegrableOn a turn → ∀ S : Set ℝ, MeasurableSet S → S ⊆ turn → ∀ P : ℝ → ℝ → Prop, (∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ) →
    ∀ lam : ℝ, 0 < lam → ∀ ε > 0, ∃ (M : ℕ) (x r : Fin M → ℝ), (∀ l, 0 < r l ∧ r l ≤ ε ∧ P (x l) (r l) ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) ∧
      (Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) ∧
      volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε ∧
      ∑ l, μ.real (Metric.closedBall (e (x l)) (lam * r l)) ≤ 2 * lam * (∫ t in S, a t) + ε
open Classical in
def kept (A : Finset R2d) (Q : Cut) : Finset R2d := {p ∈ A | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p}
open Classical in
def keptRim (A : Finset R2d) (Q : Cut) : Finset R2d := {p ∈ A | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull A)}
def topPart (A : Finset R2d) (Q : Cut) : Set R2d := {z ∈ hull A | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z}
structure InWindow (A : Finset R2d) (o : R2d) (x ρ h κ : ℝ) (Q : Cut) : Prop where
  z₀ : Q.z₀ = o + radius A • e x
  φ : Q.φ = x - π / 2
  ℓ : Q.ℓ = radius A * ρ * (1 - 2 * h)
  σ : Q.σ = κ
  lo : -(3 * h * (radius A * ρ)) ≤ Q.c
  hi : Q.c ≤ -(h / 2 * (radius A * ρ))
def KeptCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∃ κ₀ > (0 : ℝ), ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → ρ ≤ h / 10 → ∃ D₀ : ℝ,
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (o : R2d) (𝒯 : Finset (Finset R2d)), Hoop A k v → Erdos99Lean.IsMinimalOptimum A.card A → RoundAt A o → IsDelaunay A 𝒯 →
      D₀ ≤ Metric.diam (A : Set R2d) → ∀ (x θl : ℝ) (ol : R2d),
      Fits (unitLattice θl ol) (A : Set R2d) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2) →
      ∃ Q : Cut, InWindow A o x ρ h κ Q ∧ Q.θ = θl ∧ ∀ d : R2d, Q.Skew d → GenDir A d →
        volume.real (topPart A Q \ Q.lowD d) - √3 / 2 * ((kept A Q).card : ℝ) + √3 / 4 * ((keptRim A Q).card : ℝ) ≤
          exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) + C * h * (radius A * ρ)
def dT (θ : ℝ) (d : R2d) : Set R2d := (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).D d 0
def WindowMove : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ₀ h δ : ℝ), GoodTilt τ₀ → 0 < h → h ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → ∃ κ₀ > (0 : ℝ), ∃ S : ℝ, 0 ≤ S ∧ ∃ ρ₀ > (0 : ℝ), ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ →
    0 < ρ → ρ ≤ ρ₀ → ∃ D₀ : ℝ, ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (o : R2d), Hoop A k v → RoundAt A o → D₀ ≤ Metric.diam (A : Set R2d) →
      ∀ (x : ℝ) (Q : Cut), InWindow A o x ρ h κ Q → tiltDist Q.θ (x - π / 2 + τ₀) ≤ κ₀ → ∀ (θ : ℝ) (o₀ d : R2d), |θ - Q.θ| * (radius A * ρ) ≤ κ₀ → Q.Skew (rot (Q.θ - θ) d) →
        ∃ (K : Finset R2d) (Kb : Set R2d), Sep (K : Set R2d) ∧ K.card = (kept A Q).card ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
          (∀ p ∈ K, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x p) ∧ volume Kb ≠ ⊤ ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) →
            -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z → z ∈ Kb) ∧
          volume.real Kb ≤ volume.real (topPart A Q \ Q.lowD (rot (Q.θ - θ) d)) + C * (h + δ) * (radius A * ρ)
def WindowRim : Prop :=
  ∀ (N : ℕ) (B S h : ℝ), 4 ≤ N → 0 ≤ B → 0 ≤ S → 0 < h → h ≤ 1 / 8 → ∀ ρ ρ' : ℝ, 0 < ρ → ρ ≤ h / 10 → 0 < ρ' → ρ' ≤ h / 10 → ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) → ∀ x : ℝ,
      (∀ η : ℝ, 0 < η → η ≤ 1 / 8 → ∀ j, (∀ m : ℤ, ρ / 2 ≤ |bd α N j - π / 2 - x - 2 * π * m|) → ∀ p q, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 →
        -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 → |wpos A o x q| ≤ radius A * ρ * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ)) ≤ wlvl A o x q →
        1 ≤ dist p q) ∧
      (∀ j, (∃ m : ℤ, |bd α N j - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) → ∀ z, dist z (bv v N j) ≤ N + 8 →
        |wpos A o x z| ≤ radius A * ρ * (1 / 2 - h) ∧ -(h / 4 * (radius A * ρ)) ≤ wlvl A o x z) ∧
      (∀ J : Finset ℕ, (∀ j ∈ J, j < k / N ∧ ∃ m : ℤ, |bd α N j - π / 2 - x - 2 * π * m| ≤ ρ * (1 / 2 - 2 * h)) → ∀ G : Finset R2d,
        (∀ p ∈ A, p ∈ frontier (hull A) → |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) → -(h / 4 * (radius A * ρ)) ≤ wlvl A o x p → p ∈ G) → N * J.card ≤ G.card) ∧
      (∀ x' : ℝ, (∀ m : ℤ, (ρ + ρ') / 2 ≤ |x - x' - 2 * π * m|) → ∀ p q, |wpos A o x p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ)) ≤ wlvl A o x p →
        |wpos A o x' q| ≤ radius A * ρ' * (1 / 2 - h) + S + 1 → -(4 * h * (radius A * ρ')) ≤ wlvl A o x' q → 1 ≤ dist p q)
end
end E99Hoop.Exchange
end

section -- E99Hoop.Price.Coords
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
noncomputable section
variable {z₀ : R2d} {φ : ℝ}
theorem pos_eq (z₀ : R2d) (φ : ℝ) (z : R2d) : pos z₀ φ z = (z 0 - z₀ 0) * Real.cos φ + (z 1 - z₀ 1) * Real.sin φ := by
  simp only [pos, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord]
theorem lvl_eq (z₀ : R2d) (φ : ℝ) (z : R2d) : lvl z₀ φ z = -(z 0 - z₀ 0) * Real.sin φ + (z 1 - z₀ 1) * Real.cos φ := by
  simp only [lvl, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring
theorem dist_sq_pos_lvl (z₀ : R2d) (φ : ℝ) (a b : R2d) :
    dist a b ^ 2 = (pos z₀ φ a - pos z₀ φ b) ^ 2 + (lvl z₀ φ a - lvl z₀ φ b) ^ 2 := by
  rw [dist_sq_eq, pos_eq, pos_eq, lvl_eq, lvl_eq]
  linear_combination (-(a 0 - b 0) ^ 2 - (a 1 - b 1) ^ 2) * Real.sin_sq_add_cos_sq φ
theorem abs_pos_sub_le (z₀ : R2d) (φ : ℝ) (a b : R2d) : |pos z₀ φ a - pos z₀ φ b| ≤ dist a b := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_pos_lvl z₀ φ]
  nlinarith [sq_nonneg (lvl z₀ φ a - lvl z₀ φ b)]
theorem abs_lvl_sub_le (z₀ : R2d) (φ : ℝ) (a b : R2d) : |lvl z₀ φ a - lvl z₀ φ b| ≤ dist a b := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_pos_lvl z₀ φ]
  nlinarith [sq_nonneg (pos z₀ φ a - pos z₀ φ b)]
theorem dist_le_pos_lvl (z₀ : R2d) (φ : ℝ) (a b : R2d) : dist a b ≤ |pos z₀ φ a - pos z₀ φ b| + |lvl z₀ φ a - lvl z₀ φ b| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [dist_sq_pos_lvl z₀ φ, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (pos z₀ φ a - pos z₀ φ b)) (abs_nonneg (lvl z₀ φ a - lvl z₀ φ b))]
def pt (z₀ : R2d) (φ x y : ℝ) : R2d := z₀ + (x • e φ + y • e (φ + π / 2))
theorem pos_pt (z₀ : R2d) (φ x y : ℝ) : pos z₀ φ (pt z₀ φ x y) = x := by
  rw [pos, pt, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left, inner_e_e, inner_e_e, sub_self, add_sub_cancel_left,
    Real.cos_zero, Real.cos_pi_div_two]
  simp
theorem lvl_pt (z₀ : R2d) (φ x y : ℝ) : lvl z₀ φ (pt z₀ φ x y) = y := by
  rw [lvl, pt, add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left, inner_e_e, inner_e_e, sub_self,
    show φ - (φ + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_two]
  simp
theorem lvl_flip (z₀ : R2d) (φ : ℝ) (z : R2d) : lvl z₀ (φ + π) z = -lvl z₀ φ z := by
  rw [lvl_eq, lvl_eq, Real.sin_add_pi, Real.cos_add_pi]
  ring
theorem pos_flip (z₀ : R2d) (φ : ℝ) (z : R2d) : pos z₀ (φ + π) z = -pos z₀ φ z := by
  rw [pos_eq, pos_eq, Real.sin_add_pi, Real.cos_add_pi]
  ring
theorem slab_flip (z₀ : R2d) (φ l a c : ℝ) : slab z₀ (φ + π) l (-c) (-a) = slab z₀ φ l a c := by
  ext z
  rw [mem_slab, mem_slab, lvl_flip, pos_flip, abs_neg, neg_le_neg_iff, neg_le_neg_iff]
  tauto
theorem slab_mono {l a c l' a' c' : ℝ} (hl : l ≤ l') (ha : a' ≤ a) (hc : c ≤ c') : slab z₀ φ l a c ⊆ slab z₀ φ l' a' c' := by
  intro z hz
  rw [mem_slab] at hz ⊢
  exact ⟨hz.1.trans hl, ha.trans hz.2.1, hz.2.2.trans hc⟩
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
variable {z₀ : R2d} {φ : ℝ}
theorem E99Hoop.CleanOn.hp_mono {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (h : CleanOn 𝒯 U) (hV : V ⊆ U) : CleanOn 𝒯 V :=
  ⟨fun T hT hm => h.1 T hT (hm.mono (Set.inter_subset_inter_right _ hV)), hV.trans h.2⟩
end
namespace E99Hoop.Price
noncomputable section
variable {z₀ : R2d} {φ : ℝ}
theorem inner_J_sub (z₀ : R2d) (φ : ℝ) (P a b : R2d) : (inner ℝ P (J (b - a)) : ℝ) =
    (pos z₀ φ b - pos z₀ φ a) * inner ℝ P (e (φ + π / 2)) - (lvl z₀ φ b - lvl z₀ φ a) * inner ℝ P (e φ) := by
  simp only [pos_eq, lvl_eq, inner_eq, PiLp.sub_apply, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  linear_combination (P 0 * (b 1 - a 1) - P 1 * (b 0 - a 0)) * Real.sin_sq_add_cos_sq φ
theorem centroid_mem_hull {T : Finset R2d} (h : T.card = 3) : centroid T ∈ hull T := by
  have h1 : (T.centerMass (fun _ => (1 : ℝ)) id) ∈ convexHull ℝ (T : Set R2d) :=
    T.centerMass_mem_convexHull (fun _ _ => zero_le_one) (by rw [Finset.sum_const, h]; norm_num) fun i hi => Finset.mem_coe.2 hi
  rw [Finset.centerMass] at h1
  simpa [centroid, h] using h1
theorem abs_pos_sub_le_two {T : Finset R2d} (hA : AdmissibleF T) {x y : R2d} (hx : x ∈ hull T) (hy : y ∈ hull T) :
    |pos z₀ φ x - pos z₀ φ y| ≤ 2 := (abs_pos_sub_le _ _ _ _).trans (hA.dist_le_two_of_mem hx hy)
theorem abs_lvl_sub_le_two {T : Finset R2d} (hA : AdmissibleF T) {x y : R2d} (hx : x ∈ hull T) (hy : y ∈ hull T) :
    |lvl z₀ φ x - lvl z₀ φ y| ≤ 2 := (abs_lvl_sub_le _ _ _ _).trans (hA.dist_le_two_of_mem hx hy)
open Classical in
theorem card_near_le {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hA : ∀ T ∈ 𝒮, AdmissibleF T)
    (z₀ : R2d) (φ p₀ a H : ℝ) (hH : 0 ≤ H)
    (hm : ∀ T ∈ 𝒮, ∃ x ∈ hull T, |pos z₀ φ x - p₀| ≤ 8 ∧ a ≤ lvl z₀ φ x ∧ lvl z₀ φ x ≤ a + H) :
    (𝒮.card : ℝ) ≤ 2592 * (H / 8 + 1) := by
  set N := ⌊H / 8⌋₊ with hN
  have h1 : 𝒮 ⊆ (Finset.range (N + 1)).biUnion fun j =>
      𝒮.filter fun T => (convexHull ℝ (T : Set R2d) ∩ Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty := by
    intro T hT
    obtain ⟨x, hx, h2, h3, h4⟩ := hm T hT
    have h5 : 0 ≤ (lvl z₀ φ x - a) / 8 := by linarith
    have h6 := Nat.floor_le h5
    have h7 := Nat.lt_floor_add_one ((lvl z₀ φ x - a) / 8)
    refine Finset.mem_biUnion.2 ⟨⌊(lvl z₀ φ x - a) / 8⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))),
      Finset.mem_filter.2 ⟨hT, x, hx, ?_⟩⟩
    rw [Metric.mem_closedBall]
    refine (dist_le_pos_lvl z₀ φ _ _).trans ?_
    rw [pos_pt, lvl_pt]
    have h8 : |lvl z₀ φ x - (a + 8 * (⌊(lvl z₀ φ x - a) / 8⌋₊ : ℝ))| ≤ 8 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h2 : ∀ j ∈ Finset.range (N + 1), ((𝒮.filter fun T : Finset R2d => (convexHull ℝ (T : Set R2d) ∩
      Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty).card : ℝ) ≤ 2592 := by
    intro j _
    have := h.card_meeting_le ((Finset.filter_subset _ _).trans h𝒮) (z := pt z₀ φ p₀ (a + 8 * j)) (r := 16) (by norm_num)
      (fun T hT => hA T (Finset.mem_filter.1 hT).1) fun T hT => (Finset.mem_filter.1 hT).2
    linarith
  have h3 : (𝒮.card : ℝ) ≤ ∑ j ∈ Finset.range (N + 1), ((𝒮.filter fun T : Finset R2d => (convexHull ℝ (T : Set R2d) ∩
      Metric.closedBall (pt z₀ φ p₀ (a + 8 * j)) 16).Nonempty).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h4 := h3.trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h5 : (N : ℝ) ≤ H / 8 := Nat.floor_le (by positivity)
  push_cast at h4
  nlinarith
end
end E99Hoop.Price
end

section -- E99Hoop.Rim.Parts
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
noncomputable section
def pieceBad (τ : ℝ) (o : R2d) (P : Set R2d) (V : Finset R2d) (N T s : ℝ) : Set R2d :=
  {z | (s - 3 ≤ z 0 ∧ z 0 ≤ s + N + 3) ∧ (-(T + 3) ≤ z 1 ∧ z 1 ≤ 0) ∧
    ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ (0 < x 1 ∨ ∃ p ∈ V, dist x (p + !₂[s, 0]) < 1)}
def WallOfPieces : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P : Set R2d) (V : Finset R2d) (N T S β : ℝ), GoodTilt τ → Exchange.Tile τ P → Sep (V : Set R2d) → 1 ≤ N → 0 ≤ T → 0 ≤ S →
    (∀ p ∈ V, (0 ≤ p 0 ∧ p 0 ≤ N) ∧ -T ≤ p 1 ∧ p 1 ≤ 0) →
    (∀ (o : R2d) (t₀ : ℝ), ∃ s, t₀ ≤ s ∧ s ≤ t₀ + S ∧ volume.real (pieceBad τ o P V N T s) ≤ β) →
    (w τ - √3 / 4) * N ≤ β - √3 / 2 * V.card + C * (S + 1)
open Classical in
def FlatSlab : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ ca cb m θ τ : ℝ) (o : R2d) (n : ℕ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) ca (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set R2d) (slab z₀ φ (ℓ / 2 + 10) ca cb) η m →
      n ≤ (Y.filter fun p => |pos z₀ φ p| ≤ ℓ / 2 ∧ p ∈ frontier (hull Y) ∧ -η ≤ lvl z₀ φ p).card →
      GoodTilt τ → |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      w τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) ca η) + C * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)
end
end Rim
end E99Hoop
end

section -- E99Hoop.Lattice.Bridge
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat.WB
noncomputable section
theorem CleanOn.mono {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (h : CleanOn 𝒯 U) (hVU : V ⊆ U) : CleanOn 𝒯 V :=
  ⟨fun T hT hm => h.1 T hT (hm.mono (Set.inter_subset_inter_right _ hVU)), hVU.trans h.2⟩
theorem exMeet_nonneg {𝒯 : Finset (Finset R2d)} {U : Set R2d} (h : CleanOn 𝒯 U) : 0 ≤ exMeet 𝒯 U := by
  classical
  rw [exMeet]
  refine Finset.sum_nonneg fun T hT => ?_
  rw [Finset.mem_filter] at hT
  exact (h.1 T hT.1 hT.2).exF_nonneg
theorem exMeet_mono {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (h : CleanOn 𝒯 U) (hVU : V ⊆ U) : exMeet 𝒯 V ≤ exMeet 𝒯 U := by
  classical
  rw [exMeet, exMeet]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T hT _ => ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.mono (Set.inter_subset_inter_right _ hVU)⟩
  · rw [Finset.mem_filter] at hT
    exact (h.1 T hT.1 hT.2).exF_nonneg
theorem ball_sub {z w : R2d} {r s : ℝ} (h : dist w z + r ≤ s) : Metric.closedBall w r ⊆ Metric.closedBall z s :=
  Metric.closedBall_subset_closedBall' (by linarith)
theorem fit_big {Y : Set R2d} {z : R2d} {ρ r : ℝ} (hR : Rig Y z ρ) (hr : 1 ≤ r) (θ : ℝ) (o : R2d) : LocFit Y z θ o r := by
  constructor
  · intro y _ _
    obtain ⟨p, hp, h⟩ := unitLattice_cover θ o y
    exact ⟨p, hp, h.trans hr⟩
  · intro p _ hd
    obtain ⟨y, hy, h⟩ := hR.1 p hd
    exact ⟨y, hy, by rw [dist_comm]; exact h.trans hr⟩
theorem abs_int_ge {k : ℤ} (hk : k ≠ 0) : π / 3 ≤ |(k : ℝ) * (π / 3)| := by
  have h : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hp := Real.pi_pos
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < π / 3 by positivity)]
  nlinarith
theorem step_core {Y : Set R2d} {z z' o₁ o₂ : R2d} {θ δ δ' ρ : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000)
    (h : LocFit Y z (θ + δ) o₁ ρ) (h' : LocFit Y z' (θ + δ') o₂ ρ) (hz : dist z' z ≤ 1) (hδ : |δ| ≤ π / 6) (hδ' : |δ'| ≤ π / 6) :
    (chi δ = 0 ∧ chi δ' = 0) ∨ (|δ' - δ| ≤ 8 * ρ ∧ ∀ i, ‖bw (θ + δ') o₂ i z' - bw (θ + δ) o₁ i z'‖ ≤ 256 * ρ) := by
  obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
  obtain ⟨⟨k, hk⟩, p, hp, p', hp', hpz, hpp⟩ := pair h h' (by rw [dist_comm]; exact hz) hy hyz h0 h0 (by linarith)
  rw [add_sub_add_left_eq_sub] at hk
  by_cases hk0 : k = 0
  · right
    rw [hk0, Int.cast_zero, zero_mul, sub_zero] at hk
    have h2 : |δ' - δ| ≤ 8 * ρ := by linarith
    refine ⟨h2, fun i => ?_⟩
    have h3 := bw_near (s := 8 * ρ) (by rw [add_sub_add_left_eq_sub]; exact h2) hp hp' (by linarith) i z'
    have h4 : dist z' p ≤ 3 := by linarith [dist_triangle z' z p, dist_comm p z]
    nlinarith
  · left
    have h2 := abs_int_ge hk0
    have h3 := Real.pi_gt_d2
    have h4 := abs_sub_abs_le_abs_sub ((k : ℝ) * (π / 3)) (δ' - δ)
    rw [abs_sub_comm ((k : ℝ) * (π / 3))] at h4
    have h5 := abs_sub δ' δ
    exact ⟨chi_eq_zero (by linarith), chi_eq_zero (by linarith)⟩
theorem fit_core {Y : Set R2d} {z o o₁ : R2d} {θ δ ρ r : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (hr : 0 ≤ r)
    (h : LocFit Y z (θ + δ) o₁ ρ) (h' : LocFit Y z θ o r) (hδ : |δ| ≤ π / 6) :
    |δ| ≤ 200 * (r + ρ) ∧ ∀ i, ‖(chi δ : ℂ) * rel θ o (θ + δ) o₁ i z - 1‖ ≤ 200 * (r + ρ) := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  by_cases hs : r + ρ ≤ 1 / 100
  · obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
    obtain ⟨⟨k, hk⟩, p, hp, p', hp', hpz, hpp⟩ := pair h' h (by rw [dist_self]; norm_num) hy hyz hr h0 (by linarith)
    rw [add_sub_cancel_left] at hk
    have hk0 : k = 0 := by
      by_contra hk0
      have h2 := abs_int_ge hk0
      have h5 := abs_sub_abs_le_abs_sub ((k : ℝ) * (π / 3)) δ
      rw [abs_sub_comm ((k : ℝ) * (π / 3))] at h5
      linarith
    rw [hk0, Int.cast_zero, zero_mul, sub_zero] at hk
    refine ⟨by linarith, fun i => ?_⟩
    rw [chi_eq_one (by linarith), Complex.ofReal_one, one_mul, ← rel_self θ o i z, norm_rel_sub]
    have h5 := bw_near (s := 4 * (r + ρ)) (by rw [add_sub_cancel_left]; exact hk) hp hp' (by linarith) i z
    have h6 : dist z p ≤ 2 := by rw [dist_comm]; exact hpz
    nlinarith
  · rw [not_le] at hs
    refine ⟨by linarith, fun i => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_rel, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _)]
    linarith [chi_le_one δ]
theorem uncut {c t : ℝ} {u w : ℂ} (hc : c ≤ 1) (hc0 : 0 ≤ c) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ‖(c : ℂ) * u - w‖ ≤ t) :
    1 - t ≤ c ∧ ‖u - w‖ ≤ 2 * t := by
  have h1 : ‖(c : ℂ) * u‖ = c := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0]
  have h2 : 1 - t ≤ c := by
    have := norm_sub_norm_le w ((c : ℂ) * u)
    rw [norm_sub_rev, h1, hw] at this
    linarith
  refine ⟨h2, ?_⟩
  have h3 : u - w = ((1 - c : ℝ) : ℂ) * u + ((c : ℂ) * u - w) := by push_cast; ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith
theorem ph_sub (δ : ℝ) : ph δ 1 - ph δ 2 = -(4 * π * Real.sin δ) := by
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.cos (2 * π * 2 / 3) = -(1 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have h4 : Real.sin (2 * π * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  simp only [ph, Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, mul_one, Real.cos_add, h1, h2, h3, h4, two_div_sqrt3]
  linear_combination (-(4 * π * Real.sin δ) / 3) * sqrt3_sq
theorem norm_cw_neg_sub (x y : ℝ) : ‖cw (-x) - cw (-y)‖ = ‖cw x - cw y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cw_sub_sq, norm_cw_sub_sq, ← Real.cos_neg]
  congr 3
  ring
theorem tilt_core {δ ω s : ℝ} (hδ : |δ| ≤ 1 / 3) (hω : |ω| ≤ 1 / 100) (hs : s ≤ 1 / 1000) (h : ∀ k, ‖zt δ k - zt ω k‖ ≤ 4 * s) :
    |δ - ω| ≤ 4 * s := by
  have hs0 : 0 ≤ s := by linarith [(norm_nonneg _).trans (h 0)]
  have a1 : ‖cw (ph δ 1) - cw (ph ω 1)‖ ≤ 4 * s := h 1
  have a2 : ‖cw (ph δ 2) - cw (ph ω 2)‖ ≤ 4 * s := h 2
  have a3 : ‖cw (ph δ 1 - ph δ 2) - cw (ph ω 1 - ph ω 2)‖ ≤ 8 * s := by
    rw [sub_eq_add_neg (ph δ 1), sub_eq_add_neg (ph ω 1), cw_add, cw_add]
    have e1 : cw (ph δ 1) * cw (-ph δ 2) - cw (ph ω 1) * cw (-ph ω 2) =
        (cw (ph δ 1) - cw (ph ω 1)) * cw (-ph δ 2) + cw (ph ω 1) * (cw (-ph δ 2) - cw (-ph ω 2)) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_cw, norm_cw, norm_cw_neg_sub]
    linarith
  obtain ⟨m, hm⟩ := cw_near a3
  rw [ph_sub, ph_sub] at hm
  have hp := Real.pi_gt_three
  have b1 : |Real.sin δ| ≤ 1 / 3 := Real.abs_sin_le_abs.trans hδ
  have b2 : |Real.sin ω| ≤ 1 / 100 := Real.abs_sin_le_abs.trans hω
  have hm0 : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h2 : |2 * π * (m : ℝ)| ≤ 16 * s + 4 * π * (1 / 3 + 1 / 100) := by
      rw [show 2 * π * (m : ℝ) = -(-(4 * π * Real.sin δ) - -(4 * π * Real.sin ω) - 2 * π * m) + 4 * π * (Real.sin ω - Real.sin δ) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 4 * π by positivity)]
      have h3 := abs_sub (Real.sin ω) (Real.sin δ)
      nlinarith
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at h2
    nlinarith
  have b3 : |Real.sin δ - Real.sin ω| ≤ 4 / 3 * s := by
    rw [hm0, Int.cast_zero, mul_zero, sub_zero, show -(4 * π * Real.sin δ) - -(4 * π * Real.sin ω) = -(4 * π * (Real.sin δ - Real.sin ω)) by ring,
      abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 4 * π by positivity)] at hm
    nlinarith [abs_nonneg (Real.sin δ - Real.sin ω)]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two] at b3
  have c1 := abs_le.1 hδ
  have c2 := abs_le.1 hω
  have c3 : 9 / 10 ≤ |Real.cos ((δ + ω) / 2)| := by
    refine le_trans ?_ (le_abs_self _)
    have := Real.one_sub_sq_div_two_le_cos (x := (δ + ω) / 2)
    nlinarith
  have c4 : 3 / 5 * |(δ - ω) / 2| ≤ |Real.sin ((δ - ω) / 2)| := by
    have h1 : |(δ - ω) / 2| ≤ π / 2 := by
      rw [abs_le]
      constructor <;> linarith
    refine le_trans ?_ (Real.mul_abs_le_abs_sin h1)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have c5 : |(δ - ω) / 2| = |δ - ω| / 2 := by rw [abs_div, abs_two]
  rw [c5] at c4
  have c6 : 0 ≤ |δ - ω| := abs_nonneg _
  have c7 := mul_le_mul c4 c3 (by norm_num) (abs_nonneg _)
  nlinarith
theorem conv_core {Y : Set R2d} {z o' o₁ : R2d} {θ₁ θ' ρ s : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ s) (hs : s ≤ 1 / 10000)
    (h : LocFit Y z θ₁ o₁ ρ) (hθ : |θ' - θ₁| ≤ 4 * s) (hb : ∀ i, ‖bw θ₁ o₁ i z - bw θ' o' i z‖ ≤ 2 * s) : LocFit Y z θ' o' (1000 * s) := by
  obtain ⟨p, hp, hpz⟩ := unitLattice_cover θ₁ o₁ z
  have key : ∀ i, ‖bw θ' o' i p - 1‖ ≤ 66 * s := by
    intro i
    have h2 : ‖bw θ' o' i p - 1‖ = ‖bw θ' o' i z - bw θ' p i z‖ := by
      rw [bw_shift θ' o' p i z, show bw θ' p i z * bw θ' o' i p - bw θ' p i z = bw θ' p i z * (bw θ' o' i p - 1) by ring, norm_mul, norm_bw, one_mul]
    have h3 := bw_near hθ hp (self_mem_unitLattice θ' p) (by rw [dist_self]; linarith) i z
    have h4 := norm_sub_le_norm_sub_add_norm_sub (bw θ' o' i z) (bw θ₁ o₁ i z) (bw θ' p i z)
    have h5 := hb i
    have h6 := norm_sub_rev (bw θ' o' i z) (bw θ₁ o₁ i z)
    have h7 := norm_sub_rev (bw θ₁ o₁ i z) (bw θ' p i z)
    rw [h2]
    nlinarith
  obtain ⟨p', hp', hpp⟩ := exists_site key
  refine (fit_near hR h0 (by linarith) h (s := 66 * s) (by linarith) (by linarith) hp hp' (by rw [dist_comm]; linarith) hpp).mono ?_
  linarith
end
end E99Hoop.Lat.WB
namespace E99Hoop.Lat
open WB
theorem wavesExist (h1 : LocRigid) (h2 : CoverOfClean) : WavesExist := by
  obtain ⟨K₀, hK₀, hrig⟩ := h1
  refine ⟨10000 * K₀, by linarith, ?_⟩
  intro Y 𝒯 x θ o D hD hsep hdel hclean
  have hc : ∀ n ∈ HX D, CleanOn 𝒯 (Metric.closedBall (nd θ x n) 60) := by
    intro n hn
    refine CleanOn.mono hclean (ball_sub ?_)
    linarith [dist_nd_le (θ := θ) x hn (by linarith)]
  have hloc : ∀ n ∈ HX D, 0 ≤ locEx 𝒯 (nd θ x n) := fun n hn => exMeet_nonneg (hc n hn)
  have hfit : ∀ n ∈ HX D, ∀ w, dist w (nd θ x n) ≤ 1 → ∃ (θ₁ : ℝ) (o₁ : R2d),
      LocFit Y w θ₁ o₁ (K₀ * exMeet 𝒯 (Metric.closedBall w 50)) := by
    intro n hn w hw
    exact hrig Y 𝒯 w hsep hdel (CleanOn.mono (hc n hn) (ball_sub (by linarith)))
  have hex : ∀ n ∈ HX D, ∀ w, dist w (nd θ x n) ≤ 1 → K₀ * exMeet 𝒯 (Metric.closedBall w 50) ≤ K₀ * locEx 𝒯 (nd θ x n) := by
    intro n hn w hw
    exact mul_le_mul_of_nonneg_left (exMeet_mono (hc n hn) (ball_sub (by linarith))) (by linarith)
  have hRig : ∀ n ∈ HX D, Rig Y (nd θ x n) (K₀ * locEx 𝒯 (nd θ x n)) := by
    intro n hn
    constructor
    · intro w hw
      exact h2 Y 𝒯 _ w hdel (hc n hn) (Metric.mem_closedBall.2 (by linarith))
    · intro w hw
      obtain ⟨θ₁, o₁, h⟩ := hfit n hn w hw
      exact ⟨θ₁, o₁, h.mono (hex n hn w hw)⟩
  have hpick : ∀ n : G, ∃ q : ℝ × R2d, |q.1| ≤ π / 6 ∧
      (n ∈ HX D → LocFit Y (nd θ x n) (θ + q.1) q.2 (K₀ * exMeet 𝒯 (Metric.closedBall (nd θ x n) 50))) := by
    intro n
    by_cases hn : n ∈ HX D
    · obtain ⟨θ₁, o₁, h⟩ := hfit n hn _ (by rw [dist_self]; norm_num)
      obtain ⟨δ, hδ, he⟩ := pick θ θ₁ o₁
      refine ⟨(δ, o₁), hδ, fun _ => ?_⟩
      rw [LocFit] at h ⊢
      rw [he]
      exact h
    · exact ⟨(0, 0), by rw [abs_zero]; positivity, fun h => absurd h hn⟩
  choose q hq hqf using hpick
  classical
  set δ : G → ℝ := fun n => (q n).1 with hδdef
  set u : Fin 3 → G → ℂ := fun i n => rel θ o (θ + δ n) (q n).2 i (nd θ x n) with hudef
  set μ : G → ℝ := fun n => if n ∈ HX D then 10000 * K₀ * locEx 𝒯 (nd θ x n) else 0 with hμdef
  have hμ : ∀ n ∈ HX D, μ n = 10000 * K₀ * locEx 𝒯 (nd θ x n) := fun n hn => if_pos hn
  have hπ := Real.pi_lt_d2
  have hu : ∀ i n, ‖u i n‖ = 1 := fun i n => norm_rel _ _ _ _ _ _
  have hself : ∀ n ∈ HX D, LocFit Y (nd θ x n) (θ + δ n) (q n).2 (K₀ * locEx 𝒯 (nd θ x n)) := by
    intro n hn
    exact (hqf n hn).mono (hex n hn _ (by rw [dist_self]; norm_num))
  have hstep : ∀ n ∈ HX D, ∀ j, n + E j ∈ HX D → (chi (δ n) = 0 ∧ chi (δ (n + E j)) = 0) ∨
      (|δ (n + E j) - δ n| ≤ μ n ∧ ∀ i, ‖u i (n + E j) - zt (δ n) (i - j) * u i n‖ ≤ μ n) := by
    intro n hn j hnj
    have hdist := dist_nd_step θ x n j
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    have hu' : ∀ i, u i (n + E j) - zt (δ n) (i - j) * u i n = rel θ o (θ + δ (n + E j)) (q (n + E j)).2 i (nd θ x (n + E j)) -
        rel θ o (θ + δ n) (q n).2 i (nd θ x (n + E j)) := fun i => by rw [rel_step θ o x (δ n)]
    rw [hμ n hn]
    by_cases hs : K₀ * locEx 𝒯 (nd θ x n) ≤ 1 / 1000
    · rcases step_core (hRig n hn) hρ0 hs (hself n hn) ((hqf _ hnj).mono (hex n hn _ hdist.le)) hdist.le (hq n) (hq _) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.1.trans (by linarith), fun i => ?_⟩
        rw [hu', norm_rel_sub]
        exact (h.2 i).trans (by linarith)
    · rw [not_le] at hs
      refine Or.inr ⟨?_, fun i => ?_⟩
      · have a1 := abs_sub (δ (n + E j)) (δ n)
        have a2 : |δ n| ≤ π / 6 := hq n
        have a3 : |δ (n + E j)| ≤ π / 6 := hq _
        linarith
      · rw [hu']
        refine (norm_sub_le _ _).trans ?_
        rw [norm_rel, norm_rel]
        linarith
  refine ⟨δ, u, μ, ⟨?_, hu, ?_, ?_, hstep⟩, hμ, ?_, ?_⟩
  · intro n
    have : |δ n| ≤ π / 6 := hq n
    linarith
  · intro n
    exact rel_prod _ _ _ _ _
  · intro n
    by_cases hn : n ∈ HX D
    · rw [hμ n hn]
      exact mul_nonneg (by linarith) (hloc n hn)
    · exact (if_neg hn).ge
  · intro n hn r hr hfr
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    obtain ⟨a1, a2⟩ := fit_core (hRig n hn) hρ0 hr (hself n hn) hfr (hq n)
    have a3 : 200 * (r + K₀ * locEx 𝒯 (nd θ x n)) ≤ 10000 * K₀ * (r + μ n) := by
      rw [hμ n hn]
      have b1 : 1 * (r + 10000 * K₀ * locEx 𝒯 (nd θ x n)) ≤ K₀ * (r + 10000 * K₀ * locEx 𝒯 (nd θ x n)) :=
        mul_le_mul_of_nonneg_right hK₀ (by linarith)
      linarith
    exact ⟨a1.trans a3, fun i => (a2 i).trans a3⟩
  · intro θ' o' hθ' n hn hnj t ht hw hwj
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    have hμn := hμ n hn
    have hμ0 : 0 ≤ μ n := by rw [hμn]; linarith
    have hbig : 10000 * (t + μ n) ≤ 10000 * K₀ * (t + μ n) := by
      have := mul_le_mul_of_nonneg_right hK₀ (show 0 ≤ t + μ n by linarith)
      linarith
    by_cases hs : t + μ n ≤ 1 / 10000
    · obtain ⟨ω, rfl⟩ : ∃ ω, θ' = θ + ω := ⟨θ' - θ, by ring⟩
      rw [add_sub_cancel_left] at hθ'
      have a1 : ∀ i, 1 - t ≤ chi (δ n) ∧ ‖u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ 2 * t :=
        fun i => uncut (chi_le_one _) (chi_nonneg _) (hu i n) (norm_rel _ _ _ _ _ _) (hw i)
      have a2 : ∀ i j, ‖u i (n + E j) - rel θ o (θ + ω) o' i (nd θ x (n + E j))‖ ≤ 2 * t :=
        fun i j => (uncut (chi_le_one _) (chi_nonneg _) (hu i _) (norm_rel _ _ _ _ _ _) (hwj i j)).2
      have hchi : chi (δ n) ≠ 0 := by
        have := (a1 0).1
        intro h
        linarith
      have a3 : ∀ k, ‖zt (δ n) k - zt ω k‖ ≤ 4 * (t + μ n) := by
        intro k
        rcases hstep n hn 0 (hnj 0) with h | h
        · exact absurd h.1 hchi
        · have b1 := h.2 k
          have b2 := a2 k 0
          have b3 := (a1 k).2
          rw [rel_step] at b2
          rw [sub_zero] at b1 b2
          have b4 : (zt (δ n) k - zt ω k) * u k n = -(u k (n + E 0) - zt (δ n) k * u k n) +
              (u k (n + E 0) - zt ω k * rel θ o (θ + ω) o' k (nd θ x n)) - zt ω k * (u k n - rel θ o (θ + ω) o' k (nd θ x n)) := by ring
          have b5 : ‖zt (δ n) k - zt ω k‖ = ‖(zt (δ n) k - zt ω k) * u k n‖ := by rw [norm_mul, hu, mul_one]
          rw [b5, b4]
          refine (norm_sub_le _ _).trans ?_
          have b6 := norm_add_le (-(u k (n + E 0) - zt (δ n) k * u k n)) (u k (n + E 0) - zt ω k * rel θ o (θ + ω) o' k (nd θ x n))
          rw [norm_neg] at b6
          rw [norm_mul, norm_zt, one_mul]
          linarith
      have a4 := tilt_core (abs_lt_of_chi_ne hchi).le hθ' (by linarith) a3
      refine (conv_core (s := t + μ n) (hRig n hn) hρ0 (by linarith) hs (hself n hn) ?_ fun i => ?_).mono (by linarith)
      · rw [add_sub_add_left_eq_sub, abs_sub_comm]
        exact a4
      · rw [← norm_rel_sub θ o]
        exact (a1 i).2.trans (by linarith)
    · rw [not_le] at hs
      exact fit_big (hRig n hn) (by linarith) _ _
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Centre
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
open Classical in
theorem exMeet_eq (𝒯 : Finset (Finset R2d)) (U : Set R2d) : exMeet 𝒯 U = ∑ T ∈ 𝒯, if (hull T ∩ U).Nonempty then exF T else 0 := by
  rw [exMeet, Finset.sum_filter]
open Classical in
theorem sum_exMeet_le {ι : Type*} {𝒯 : Finset (Finset R2d)} {U : Set R2d} (h : CleanOn 𝒯 U) (s : Finset ι) (V : ι → Set R2d) (hV : ∀ i ∈ s, V i ⊆ U)
    {N : ℝ} (hN : ∀ T ∈ 𝒯, AdmissibleF T → ((s.filter fun i => (hull T ∩ V i).Nonempty).card : ℝ) ≤ N) :
    ∑ i ∈ s, exMeet 𝒯 (V i) ≤ N * exMeet 𝒯 U := by
  simp only [exMeet_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases h1 : (hull T ∩ U).Nonempty
  · have hA := h.1 T hT h1
    rw [if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hN T hT hA) hA.exF_nonneg
  · rw [if_neg h1, mul_zero]
    refine (Finset.sum_eq_zero fun i hi => if_neg fun h2 => h1 ?_).le
    exact h2.mono (Set.inter_subset_inter_right _ (hV i hi))
theorem sumLocEx : SumLocEx := by
  classical
  refine ⟨125 ^ 2, by norm_num, ?_⟩
  intro Y 𝒯 x θ D hD _ hcl
  refine sum_exMeet_le hcl (HX D) (fun n => Metric.closedBall (nd θ x n) 60) ?_ ?_
  · intro n hn
    refine Metric.closedBall_subset_closedBall' ?_
    have h1 := dist_nd_le_hN θ x n
    have h2 := mem_HX.1 hn
    linarith
  · intro T _ hA
    rcases ((HX D).filter fun n => (hull T ∩ Metric.closedBall (nd θ x n) 60).Nonempty).eq_empty_or_nonempty with h0 | ⟨n₀, hn₀⟩
    · rw [h0]
      norm_num
    obtain ⟨q, hq, -⟩ := (Finset.mem_filter.1 hn₀).2
    rw [← Finset.card_image_of_injective _ (nd_injective θ x)]
    have h := card_le_of_sep (sep_image_nd θ x ((HX D).filter fun n => (hull T ∩ Metric.closedBall (nd θ x n) 60).Nonempty)) (z := q) (ρ := 62)
      (by norm_num) (by
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨w, hw, hwn⟩ := (Finset.mem_filter.1 hn).2
        have h1 := hA.dist_le_two_of_mem hw hq
        have h2 := Metric.mem_closedBall.1 hwn
        linarith [dist_triangle_left (nd θ x n) q w])
    norm_num at h ⊢
    exact h
theorem goodCentre : GoodCentre := by
  classical
  refine ⟨1 / 1000, by norm_num, 1, ?_⟩
  intro Y 𝒯 c H η ϑ hH hη hϑ hϑη _ hcl hex
  by_contra hcon
  push Not at hcon
  choose! t ht1 ht2 ht3 using hcon
  set S := net 0 c (H / 12) with hS
  have hSc : ∀ a ∈ S, dist a c ≤ H / 20 := by
    intro a ha
    have := (netFacts 0 c (H / 12)).2.2.1 a ha
    linarith
  have hsub : ∀ a ∈ S, Metric.closedBall a (t a) ⊆ Metric.closedBall c H := by
    intro a ha
    refine Metric.closedBall_subset_closedBall' ?_
    linarith [hSc a ha, ht2 a (hSc a ha)]
  obtain ⟨u, huS, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (S : Set R2d) (fun a => a) (fun a => t a + 2) (H + 2)
    (fun a ha => by linarith [ht2 a (hSc a (Finset.mem_coe.1 ha))]) 5 (by norm_num)
  have hufin : u.Finite := S.finite_toSet.subset huS
  set V := hufin.toFinset with hV
  have hVS : ∀ a ∈ V, a ∈ S := fun a ha => Finset.mem_coe.1 (huS (hufin.mem_toFinset.1 ha))
  have h1 := sum_exMeet_le hcl V (fun a => Metric.closedBall a (t a)) (fun a ha => hsub a (hVS a ha)) (N := 1) (by
    intro T _ hA
    have : (V.filter fun a => (hull T ∩ Metric.closedBall a (t a)).Nonempty).card ≤ 1 := by
      refine Finset.card_le_one.2 ?_
      intro a ha b hb
      obtain ⟨haV, p, hp, hpa⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbV, q, hq, hqb⟩ := Finset.mem_filter.1 hb
      by_contra hne
      have hd := hdis (hufin.mem_toFinset.1 haV) (hufin.mem_toFinset.1 hbV) hne
      have h2 := hA.dist_le_two_of_mem hp hq
      rw [Metric.mem_closedBall] at hpa hqb
      have k1 : p ∈ Metric.closedBall a (t a + 2) := Metric.mem_closedBall.2 (by linarith)
      have k2 : p ∈ Metric.closedBall b (t b + 2) := Metric.mem_closedBall.2 (by linarith [dist_triangle p q b])
      exact Set.disjoint_left.1 hd k1 k2
    exact_mod_cast this)
  have h2 : η * ∑ a ∈ V, t a ≤ η * (H / 1000) := by
    calc η * ∑ a ∈ V, t a = ∑ a ∈ V, η * t a := by rw [Finset.mul_sum]
      _ ≤ ∑ a ∈ V, exMeet 𝒯 (Metric.closedBall a (t a)) := Finset.sum_le_sum fun a ha => (ht3 a (hSc a (hVS a ha))).le
      _ ≤ 1 * exMeet 𝒯 (Metric.closedBall c H) := h1
      _ ≤ ϑ * H := by rw [one_mul]; exact hex
      _ ≤ 1 / 1000 * η * H := mul_le_mul_of_nonneg_right hϑη (by linarith)
      _ = η * (H / 1000) := by ring
  have h3 : ∑ a ∈ V, t a ≤ H / 1000 := le_of_mul_le_mul_left h2 hη
  have ht0 : ∀ a ∈ V, 0 ≤ t a := fun a ha => by linarith [ht1 a (hSc a (hVS a ha))]
  have h4 : S ⊆ V.biUnion fun b => S.filter fun a => dist a b ≤ 15 * t b := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a (Finset.mem_coe.2 ha)
    have hbV : b ∈ V := hufin.mem_toFinset.2 hb
    refine Finset.mem_biUnion.2 ⟨b, hbV, Finset.mem_filter.2 ⟨ha, ?_⟩⟩
    have h5 := Metric.mem_closedBall.1 (hab (Metric.mem_closedBall_self (by linarith [ht1 a (hSc a ha)])))
    linarith [ht1 b (hSc b (hVS b hbV))]
  have h5 : (S.card : ℝ) ≤ ∑ b ∈ V, 961 * t b ^ 2 := by
    calc (S.card : ℝ) ≤ ((V.biUnion fun b => S.filter fun a => dist a b ≤ 15 * t b).card : ℝ) := by exact_mod_cast Finset.card_le_card h4
      _ ≤ ∑ b ∈ V, ((S.filter fun a => dist a b ≤ 15 * t b).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ b ∈ V, 961 * t b ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb1 := ht1 b (hSc b (hVS b hb))
        have h6 := card_le_of_sep (s := S.filter fun a => dist a b ≤ 15 * t b) (z := b) (ρ := 15 * t b)
          ((sep_net 0 c (H / 12)).mono (by exact_mod_cast Finset.filter_subset _ S)) (by linarith)
          (fun p hp => (Finset.mem_filter.1 hp).2)
        nlinarith
  have h6 : ∑ b ∈ V, t b ^ 2 ≤ (∑ b ∈ V, t b) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg ht0
  have h7 : (∑ b ∈ V, t b) ^ 2 ≤ (H / 1000) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg ht0) h3 2
  have h8 := le_card_HX (r := H / 12) (by linarith)
  rw [← card_net 0 c (H / 12), ← hS] at h8
  rw [← Finset.mul_sum] at h5
  nlinarith
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Rigid1
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem ori_sq_corner (a b c : R2d) : ori a b c ^ 2 = dist a c ^ 2 * dist b c ^ 2 - (inner ℝ (a - c) (b - c)) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, inner_eq, ori_eq]
  simp only [PiLp.sub_apply]
  ring
theorem dist_sq_corner (a b c : R2d) : dist a b ^ 2 = dist a c ^ 2 + dist b c ^ 2 - 2 * inner ℝ (a - c) (b - c) := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, inner_eq]
  simp only [PiLp.sub_apply]
  ring
theorem across_alg {u v p L C : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 0 < p) (hL : L = u + v - 2 * p) (hL2 : 2 ≤ L)
    (hC : C = u * v - p ^ 2) (hr : L * u * v ≤ 4 * C) : 1 ≤ C := by
  have h1 : 0 ≤ (u - 1) * (v - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < u * v := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ (L - 2) * (u * v) := mul_nonneg (by linarith) h2.le
  rcases le_total p 1 with hp1 | hp1
  · nlinarith
  · nlinarith
theorem sqrt3_bounds : (1.732 : ℝ) ≤ √3 ∧ √3 ≤ 1.7321 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
theorem ori_eq_exF {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) : ori a b c = 2 * exF T + √3 / 2 := by
  rw [exF, h.triVol_eq_ori]
  ring
theorem ori_lt_one {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) (he : exF T ≤ 1 / 20) : ori a b c < 1 := by
  rw [ori_eq_exF h]
  linarith [sqrt3_bounds.2]
theorem not_obtuse {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) {T T' : Finset R2d} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯)
    {a b c d : R2d} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) (hA : AdmissibleF T) (hA' : AdmissibleF T')
    (he : exF T ≤ 1 / 20) (he' : exF T' ≤ 1 / 20) : 0 < inner ℝ (a - c) (b - c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, d2, d3, -⟩ := adm_of_triOf hA h1
  have a2 : 1 ≤ dist b c ^ 2 := one_le_pow₀ d2
  have a3 : 1 ≤ dist a c ^ 2 := one_le_pow₀ (by rwa [dist_comm])
  rcases hcon.lt_or_eq with hlt | heq
  · have h3 := h.acute_across hT hT' h1 h2 hlt
    obtain ⟨-, e2, e3, O, r, hr0, hr, hb, ha, hd⟩ := adm_of_triOf hA' h2
    have b2 : 1 ≤ dist a d ^ 2 := one_le_pow₀ e2
    have b3 : 1 ≤ dist b d ^ 2 := one_le_pow₀ (by rwa [dist_comm])
    have h4 := sides_mul_eq hb ha hd
    have h5 : ori b a d ^ 2 = ori a b d ^ 2 := by rw [ori_swap, neg_sq]
    have h6 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
    have h7 : 1 ≤ ori a b d ^ 2 := by
      refine across_alg b2 b3 h3 (dist_sq_corner a b d) ?_ (ori_sq_corner a b d) ?_
      · rw [dist_sq_corner a b c]
        linarith
      · rw [h5, dist_comm b a, dist_comm d b] at h4
        have h8 := mul_nonneg (mul_nonneg zero_le_four (sq_nonneg (ori a b d))) (sub_nonneg.2 h6)
        linarith
    have h9 := ori_lt_one h2 he'
    have h10 := h2.2
    rw [← h5] at h7
    nlinarith
  · have h3 := ori_sq_corner a b c
    rw [heq] at h3
    have h9 := ori_lt_one h1 he
    have h10 := h1.2
    have h11 : 0 ≤ (dist a c ^ 2 - 1) * (dist b c ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
theorem heron_top {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ s) (h2 : y ≤ s) (h3 : s ≤ 1 + x + y) :
    0 ≤ 4 * (x * y) - (x + y - s) ^ 2 + (x + y + s) := by
  have hxy := mul_nonneg hx hy
  rcases le_total s (x + y) with h | h
  · have := mul_le_mul (by linarith : x + y - s ≤ x) (by linarith : x + y - s ≤ y) (by linarith) hx
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ s - x - y) (by linarith : 0 ≤ 1 + x + y - s)
    nlinarith
theorem heron_alg {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (h1 : A ≤ B + C) (h2 : B ≤ A + C) (h3 : C ≤ A + B) :
    A + B + C ≤ 4 * A * B - (A + B - C) ^ 2 := by
  rcases le_total A B with hAB | hAB
  · rcases le_total B C with hBC | hBC
    · have := heron_top (x := A - 1) (y := B - 1) (s := C - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · have := heron_top (x := A - 1) (y := C - 1) (s := B - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  · rcases le_total A C with hAC | hAC
    · have := heron_top (x := A - 1) (y := B - 1) (s := C - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · have := heron_top (x := B - 1) (y := C - 1) (s := A - 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
structure Tight (a b c : R2d) (μ : ℝ) : Prop where
  pos : 0 < ori a b c
  ab : 1 ≤ dist a b ^ 2 ∧ dist a b ^ 2 ≤ 1 + 15 * μ
  bc : 1 ≤ dist b c ^ 2 ∧ dist b c ^ 2 ≤ 1 + 15 * μ
  ca : 1 ≤ dist c a ^ 2 ∧ dist c a ^ 2 ≤ 1 + 15 * μ
  le_ori : √3 / 2 ≤ ori a b c
theorem Tight.rotate {a b c : R2d} {μ : ℝ} (h : Tight a b c μ) : Tight b c a μ :=
  ⟨by rw [ori_rotate]; exact h.pos, h.bc, h.ca, h.ab, by rw [ori_rotate]; exact h.le_ori⟩
theorem sides_of_acute {T : Finset R2d} {a b c : R2d} {μ : ℝ} (h : TriOf T a b c) (hA : AdmissibleF T) (he : exF T ≤ μ) (hμ : μ ≤ 1 / 20)
    (hc : 0 < inner ℝ (a - c) (b - c)) (ha : 0 < inner ℝ (b - a) (c - a)) (hb : 0 < inner ℝ (c - b) (a - b)) : Tight a b c μ := by
  obtain ⟨d1, d2, d3, -⟩ := adm_of_triOf hA h
  have a1 : 1 ≤ dist a b ^ 2 := one_le_pow₀ d1
  have a2 : 1 ≤ dist b c ^ 2 := one_le_pow₀ d2
  have a3 : 1 ≤ dist c a ^ 2 := one_le_pow₀ d3
  have e1 := dist_sq_corner a b c
  have e2 := dist_sq_corner b c a
  have e3 := dist_sq_corner c a b
  rw [dist_comm a c] at e1
  rw [dist_comm b a] at e2
  rw [dist_comm c b] at e3
  have h1 := heron_alg a1 a3 a2 (by linarith) (by linarith) (by linarith)
  rw [← four_ori_sq] at h1
  have h0 := hA.exF_nonneg
  have h2 := ori_eq_exF h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 4 * ori a b c ^ 2 = 16 * exF T ^ 2 + 8 * (√3 * exF T) + 3 := by
    rw [h2]
    linear_combination hs
  have h4 : √3 * exF T ≤ 1.7321 * exF T := mul_le_mul_of_nonneg_right sqrt3_bounds.2 h0
  have h5 : exF T ^ 2 ≤ 1 / 20 * exF T := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  exact ⟨h.2, ⟨a1, by linarith⟩, ⟨a2, by linarith⟩, ⟨a3, by linarith⟩, by linarith⟩
def tip (p q : R2d) : R2d := p + ((1 / 2 : ℝ) • (q - p) + (√3 / 2) • J (q - p))
theorem dist_sq_tip (a b c : R2d) : dist c (tip a b) ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 2 - √3 * ori a b c := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, dist_sq_eq, ori_eq]
  simp only [tip, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, J_one_coord, smul_eq_mul]
  linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) / 4 * hs
theorem Tight.dist_tip {a b c : R2d} {μ : ℝ} (h : Tight a b c μ) (hμ : 0 ≤ μ) : dist c (tip a b) ≤ 15 * μ := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := dist_sq_tip a b c
  have h2 := four_ori_sq a b c
  obtain ⟨p, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, l⟩ := h
  have h3 : 3 / 2 ≤ √3 * ori a b c := by
    have := mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg 3)
    linarith
  set A := dist a b ^ 2
  set B := dist b c ^ 2
  set C := dist c a ^ 2
  set X := dist c (tip a b) ^ 2 with hX
  have hX0 : 0 ≤ X := sq_nonneg _
  have h4 : X * ((A + B + C) / 2 + √3 * ori a b c) = ((A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2) / 2 := by
    rw [h1]
    linear_combination (-ori a b c ^ 2) * hs - 3 / 4 * h2
  have key : ∀ s t : ℝ, 1 ≤ s → s ≤ 1 + 15 * μ → 1 ≤ t → t ≤ 1 + 15 * μ → (s - t) ^ 2 ≤ (15 * μ) ^ 2 := fun s t h1 h2 h3 h4 =>
    sq_le_sq' (by linarith) (by linarith)
  have k1 := key A B a1 a2 b1 b2
  have k2 := key B C b1 b2 c1 c2
  have k3 := key C A c1 c2 a1 a2
  have h5 : X * 3 ≤ X * ((A + B + C) / 2 + √3 * ori a b c) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have h6 : X ≤ (15 * μ) ^ 2 := by linarith [sq_nonneg (15 * μ)]
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 h6
theorem dist_tip_tip {a b a' b' : R2d} {ε : ℝ} (ha : dist a a' ≤ ε) (hb : dist b b' ≤ ε) : dist (tip a b) (tip a' b') ≤ 3 * ε := by
  have e1 : tip a b - tip a' b' = (1 / 2 : ℝ) • (a - a') + (1 / 2 : ℝ) • (b - b') + (√3 / 2) • J ((b - b') - (a - a')) := by
    rw [show (b - b') - (a - a') = (b - a) - (b' - a') by abel, J_sub, tip, tip]
    module
  rw [dist_eq_norm] at *
  rw [e1]
  have n1 := norm_add_le ((1 / 2 : ℝ) • (a - a') + (1 / 2 : ℝ) • (b - b')) ((√3 / 2) • J ((b - b') - (a - a')))
  have n2 := norm_add_le ((1 / 2 : ℝ) • (a - a')) ((1 / 2 : ℝ) • (b - b'))
  have n3 := norm_sub_le (b - b') (a - a')
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at n2
  rw [norm_smul (√3 / 2), norm_J, Real.norm_of_nonneg (by positivity)] at n1
  have h0 := norm_nonneg (b - b' - (a - a'))
  have n4 : √3 / 2 * ‖b - b' - (a - a')‖ ≤ 1 * ‖b - b' - (a - a')‖ := mul_le_mul_of_nonneg_right (by linarith [sqrt3_bounds.2]) h0
  linarith
theorem apex_close {a b c a' b' : R2d} {ε μ : ℝ} (h : Tight a b c μ) (hμ : 0 ≤ μ) (ha : dist a a' ≤ ε) (hb : dist b b' ≤ ε) :
    dist c (tip a' b') ≤ 3 * ε + 15 * μ := by
  have h1 := h.dist_tip hμ
  have h2 := dist_tip_tip ha hb
  linarith [dist_triangle c (tip a b) (tip a' b')]
theorem tip_add_e (p : R2d) (α : ℝ) : tip p (p + e α) = p + e (α + π / 3) := by
  rw [tip, add_sub_cancel_left]
  congr 1
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, J_zero_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
theorem site_within (θ : ℝ) (o x : R2d) : ∃ s ∈ unitLattice θ o, dist x s ^ 2 ≤ 3 / 4 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  rw [dist_eq_norm, e1, norm_sq_lat]
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    sq_nonneg (α - round α - (β - round β))]
end
end E99Hoop.Lat
end
