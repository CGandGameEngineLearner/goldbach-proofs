import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part095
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

section -- E99Hoop.Corner.Glue
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition)
namespace E99Hoop.Corner.Glue
open E99Hoop.SecOne E99Hoop.Close
noncomputable section
def pt (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : R2d := v i + c.1 • J (e (φ i)) + c.2 • e (φ i)
theorem norm_sq_frame (α : ℝ) (w : R2d) : ‖w‖ ^ 2 = (inner ℝ (J (e α)) w) ^ 2 + (inner ℝ (e α) w) ^ 2 := by
  rw [norm_sq_eq, inner_eq, inner_eq]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (-(w 0 ^ 2) - w 1 ^ 2) * Real.sin_sq_add_cos_sq α
theorem inner_e_J (α β : ℝ) : inner ℝ (e α) (J (e β)) = Real.sin (α - β) := by
  rw [inner_eq, Real.sin_sub]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  ring
theorem inner_J_e (α β : ℝ) : inner ℝ (J (e α)) (e β) = Real.sin (β - α) := by
  rw [inner_eq, Real.sin_sub]
  simp only [J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  ring
theorem inner_J_J_e (α β : ℝ) : inner ℝ (J (e α)) (J (e β)) = Real.cos (β - α) := by
  rw [inner_J_J, inner_e_e, ← Real.cos_neg]
  congr 1
  ring
theorem norm_Je (α : ℝ) : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]
theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith
theorem inner_J_pt (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : inner ℝ (J (e (φ i))) (pt v φ i c - v i) = c.1 := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_J_J_e, inner_J_e]
  simp
theorem inner_e_pt (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : inner ℝ (e (φ i)) (pt v φ i c - v i) = c.2 := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_e_J, inner_e_e]
  simp
theorem dist_pt_sq (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) (z : R2d) :
    dist (pt v φ i c) z ^ 2 = (c.1 - inner ℝ (J (e (φ i))) (z - v i)) ^ 2 + (c.2 - inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
  have h : pt v φ i c - z = (pt v φ i c - v i) - (z - v i) := by abel
  rw [dist_eq_norm, norm_sq_frame (φ i), h, inner_sub_right _ (pt v φ i c - v i), inner_sub_right _ (pt v φ i c - v i), inner_J_pt, inner_e_pt]
theorem dist_pt_pt_sq (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c c' : ℝ × ℝ) :
    dist (pt v φ i c) (pt v φ i c') ^ 2 = (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2 := by
  rw [dist_pt_sq, inner_J_pt, inner_e_pt]
theorem norm_pt_sub_le (v : ℕ → R2d) (φ : ℕ → ℝ) (i : ℕ) (c : ℝ × ℝ) : ‖pt v φ i c - v i‖ ≤ |c.1| + |c.2| := by
  have h : pt v φ i c - v i = c.1 • J (e (φ i)) + c.2 • e (φ i) := by unfold pt; abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_Je, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem turn_le (w : Walk X o R ε v φ) (hR : 0 < R) {B k : ℕ} (hk : k ≤ B) (hB : B ≤ X.card) (i : ℕ) :
    |φ (i + k) - φ i| ≤ B / R + ε := by
  have h1 := w.lin i (i + k) (by omega) (by omega)
  have h2 : (((i + k : ℕ) : ℝ) - i) / R ≤ B / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    push_cast
    have : (k : ℝ) ≤ B := by exact_mod_cast hk
    linarith
  have h3 := (abs_le.1 h1).2
  rw [abs_of_nonneg (sub_nonneg.2 (w.mono (by omega)))]
  linarith
theorem foot (w : Walk X o R ε v φ) (hR : 0 < R) {B : ℕ} (hB : B ≤ X.card) (i : ℕ) :
    ∀ j ≤ B, ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ ≤ j * (B / R + ε) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := w.dir (i + j)
    have h3 : v (i + (j + 1)) - v i - ((j + 1 : ℕ) : ℝ) • J (e (φ i)) =
        (v (i + j) - v i - (j : ℝ) • J (e (φ i))) + J (e (φ (i + j)) - e (φ i)) := by
      rw [J_sub, ← h2, ← add_assoc]
      push_cast
      module
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖J (e (φ (i + j)) - e (φ i))‖ ≤ B / R + ε := by
      rw [norm_J]
      exact (norm_e_sub_le _ _).trans (turn_le w hR (by omega) hB i)
    push_cast
    linarith
theorem foot' (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : B ≤ X.card) {σ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (i : ℕ)
    {j : ℕ} (hj : j ≤ B) : ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ ≤ σ := by
  refine (foot w hR hB i j hj).trans (le_trans ?_ hσ)
  have : (j : ℝ) ≤ B := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_right this (by positivity)
theorem kept_height (w : Walk X o R ε v φ) {z : R2d} (hz : z ∈ convexHull ℝ (X : Set R2d)) (i : ℕ) : inner ℝ (e (φ i)) (z - v i) ≤ 0 := by
  have h := cross_nonneg_of_mem_hull (w.side i) hz
  rw [w.dir i] at h
  rw [inner_eq]
  simp only [cross, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord] at h ⊢
  linarith
theorem v_mem (w : Walk X o R ε v φ) (i : ℕ) : v i ∈ X := (w.side i).1
theorem kept_sep (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {A : Finset R2d} (hXA : X ⊆ A) (hA : Sep (A : Set R2d)) {B : ℕ} (hB : B ≤ X.card)
    {σ ρ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (hσ1 : σ ≤ 1 / 20) (hσρ : σ ≤ ρ) (hρ : 0 < ρ) (i : ℕ) {z : R2d} (hzA : z ∈ A)
    (hz : z ∈ convexHull ℝ (X : Set R2d)) {c : ℝ × ℝ} (h3 : 3 ≤ c.1) (hB3 : c.1 ≤ B - 3) (hy : √3 / 2 + ρ ≤ c.2)
    (hc : 1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2) : 1 ≤ dist (pt v φ i c) z := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hd : dist (pt v φ i c) z ^ 2 < 1 := by
    have := dist_nonneg (x := pt v φ i c) (y := z)
    nlinarith
  rw [dist_pt_sq] at hd
  have hy' := kept_height w hz i
  have hcor : ∀ j ≤ B, z ≠ v (i + j) →
      (1 - σ) ^ 2 ≤ (inner ℝ (J (e (φ i))) (z - v i) - j) ^ 2 + (inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
    intro j hj hne
    have h1 := hA z hzA _ (hXA (v_mem w (i + j))) hne
    have h2 := foot' w hR hε hB hσ i hj
    have h4 : ‖z - v (i + j)‖ ≤ ‖z - v i - (j : ℝ) • J (e (φ i))‖ + ‖v (i + j) - v i - (j : ℝ) • J (e (φ i))‖ := by
      have : z - v (i + j) = (z - v i - (j : ℝ) • J (e (φ i))) - (v (i + j) - v i - (j : ℝ) • J (e (φ i))) := by abel
      rw [this]
      exact norm_sub_le _ _
    rw [dist_eq_norm] at h1
    have h5 : 1 - σ ≤ ‖z - v i - (j : ℝ) • J (e (φ i))‖ := by linarith
    have h6 : ‖z - v i - (j : ℝ) • J (e (φ i))‖ ^ 2 =
        (inner ℝ (J (e (φ i))) (z - v i) - j) ^ 2 + (inner ℝ (e (φ i)) (z - v i)) ^ 2 := by
      rw [norm_sq_frame (φ i), inner_sub_right, inner_sub_right (e (φ i)), inner_smul_right, inner_smul_right, inner_J_J_e, inner_e_J]
      simp
    rw [← h6]
    exact pow_le_pow_left₀ (by linarith) h5 2
  have hcor' : ∀ j ≤ B, z = v (i + j) → |inner ℝ (J (e (φ i))) (z - v i) - j| ≤ σ := by
    intro j hj hzj
    have h2 := foot' w hR hε hB hσ i hj
    rw [← hzj] at h2
    have h6 : inner ℝ (J (e (φ i))) (z - v i) - j = inner ℝ (J (e (φ i))) (z - v i - (j : ℝ) • J (e (φ i))) := by
      rw [inner_sub_right _ (z - v i), inner_smul_right, inner_J_J_e]
      simp
    rw [h6]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_Je, one_mul]
    exact h2
  generalize inner ℝ (J (e (φ i))) (z - v i) = ξ at hd hcor hcor'
  generalize inner ℝ (e (φ i)) (z - v i) = y at hd hcor hy'
  have hs3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10 : |c.1 - ξ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (c.2 - y)]
  have h11 : c.2 - y < 1 := by nlinarith [sq_nonneg (c.1 - ξ)]
  obtain ⟨h12, h13⟩ := abs_lt.1 h10
  have hξ : 0 ≤ ξ := by linarith
  have hj1 := Nat.floor_le hξ
  have hj2 := Nat.lt_floor_add_one ξ
  have hjB : ⌊ξ⌋₊ + 1 ≤ B := by
    have : ((⌊ξ⌋₊ + 1 : ℕ) : ℝ) ≤ B := by push_cast; linarith
    exact_mod_cast this
  have hfin : ∀ j ≤ B, z = v (i + j) → False := by
    intro j hj hzj
    have h1 := hcor' j hj hzj
    rcases hc with hc | ⟨k, hk⟩
    · linarith
    · have h2 : 1 / 2 ≤ |c.1 - j| := by
        rw [hk]
        rcases le_or_gt (j : ℤ) k with h | h
        · have : (j : ℝ) ≤ k := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
      have h4 : 1 / 2 - σ ≤ |c.1 - ξ| := by
        have : |c.1 - j| ≤ |c.1 - ξ| + |ξ - j| := abs_sub_le _ _ _
        linarith
      have h5 : (1 / 2 - σ) ^ 2 ≤ (c.1 - ξ) ^ 2 := by
        rw [← sq_abs (c.1 - ξ)]
        exact pow_le_pow_left₀ (by linarith) h4 2
      have h6 : (√3 / 2 + ρ) ^ 2 ≤ (c.2 - y) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h7 : 1 * ρ ≤ √3 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      have h8 : (1 / 2 - σ) ^ 2 = 1 / 4 - σ + σ ^ 2 := by ring
      have h9 : (√3 / 2 + ρ) ^ 2 = 3 / 4 + √3 * ρ + ρ ^ 2 := by linear_combination hs3' / 4
      linarith [sq_nonneg σ, pow_pos hρ 2]
  have hy2 : y ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← neg_sq y]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hσ2 : (19 / 20 : ℝ) ^ 2 ≤ (1 - σ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rcases le_or_gt (ξ - ⌊ξ⌋₊) (1 / 2) with h | h
  · have h1 := hcor ⌊ξ⌋₊ (by omega) (fun h => hfin _ (by omega) h)
    have h2 : (ξ - ⌊ξ⌋₊) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    linarith
  · have h1 := hcor (⌊ξ⌋₊ + 1) hjB (fun h => hfin _ hjB h)
    push_cast at h1
    have h2 : (⌊ξ⌋₊ + 1 - ξ) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (ξ - (⌊ξ⌋₊ + 1)) ^ 2 = (⌊ξ⌋₊ + 1 - ξ) ^ 2 := by ring
    linarith
end
end E99Hoop.Corner.Glue
end

section -- E99Hoop.Corner.Limit
open Filter Topology
open scoped Classical
namespace E99Hoop.Corner
namespace Limit
noncomputable section
def wave {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (θ : ℝ) : ℝ := ∑ j ∈ C, Real.cos (θ - α j)
theorem cos_lip (u v : ℝ) : |Real.cos u - Real.cos v| ≤ |u - v| := by
  have := Real.lipschitzWith_cos.dist_le_mul u v
  simpa [Real.dist_eq] using this
theorem card_le {M : ℕ} (C : Finset (Fin M)) : (C.card : ℝ) ≤ M := by
  exact_mod_cast (by simpa using Finset.card_le_univ C : C.card ≤ M)
theorem wave_lip {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x y : ℝ) : |wave C α x - wave C α y| ≤ M * |x - y| := by
  unfold wave
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ C, (Real.cos (x - α j) - Real.cos (y - α j))| ≤ ∑ j ∈ C, |Real.cos (x - α j) - Real.cos (y - α j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ C, |x - y| := Finset.sum_le_sum fun j _ => by
        have := cos_lip (x - α j) (y - α j)
        rwa [sub_sub_sub_cancel_right] at this
    _ = C.card * |x - y| := by simp
    _ ≤ M * |x - y| := mul_le_mul_of_nonneg_right (card_le C) (abs_nonneg _)
theorem wave_abs {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x : ℝ) : |wave C α x| ≤ M := by
  unfold wave
  calc |∑ j ∈ C, Real.cos (x - α j)| ≤ ∑ j ∈ C, |Real.cos (x - α j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ C, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = C.card := by simp
    _ ≤ M := card_le C
theorem wave_cont {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) : Continuous (wave C α) := by
  unfold wave
  fun_prop
theorem wave_per {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x : ℝ) (k : ℤ) : wave C α (x + k * (2 * Real.pi)) = wave C α x := by
  unfold wave
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show x + k * (2 * Real.pi) - α j = (x - α j) + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
theorem osc {ι : Type*} (g : ℝ → ℝ) (hg : Continuous g) (F : ι → ℝ → ℝ) (hF : ∀ c, Continuous (F c)) (hanti : ∀ c, Antitone (F c)) (d : ℝ) (n : ℕ) :
    ∀ I : Finset ι, I.card = n → ∀ x y, x ≤ y → (∀ s ∈ Set.Icc x y, ∃ c ∈ I, |g s - F c s| ≤ d) → g y ≤ g x + 2 * n * d := by
  induction n with
  | zero =>
    intro I hI x y hxy h
    obtain ⟨c, hc, -⟩ := h x ⟨le_rfl, hxy⟩
    rw [Finset.card_eq_zero.mp hI] at hc
    simp at hc
  | succ n ih =>
    intro I hI x y hxy h
    obtain ⟨c, hc, hcx⟩ := h x ⟨le_rfl, hxy⟩
    have hd : 0 ≤ d := (abs_nonneg _).trans hcx
    have hT : IsCompact (Set.Icc x y ∩ {s | |g s - F c s| ≤ d}) :=
      isCompact_Icc.inter_right (isClosed_le ((hg.sub (hF c)).abs) continuous_const)
    obtain ⟨s, ⟨hsI, hsd⟩, hmax⟩ := hT.exists_isGreatest ⟨x, ⟨le_rfl, hxy⟩, hcx⟩
    have h1 : g s ≤ g x + 2 * d := by
      have h2 := hanti c hsI.1
      have h3 := abs_le.mp hcx
      have h4 := abs_le.mp (show |g s - F c s| ≤ d from hsd)
      linarith [h3.1, h4.2]
    have h5 : g y ≤ g s + 2 * n * d := by
      rcases eq_or_lt_of_le hsI.2 with he | hlt
      · rw [he]
        have : 0 ≤ 2 * (n : ℝ) * d := by positivity
        linarith
      · have hev : ∀ᶠ t in 𝓝[>] s, g y ≤ g t + 2 * n * d := by
          filter_upwards [Ioc_mem_nhdsGT hlt] with t ht
          refine ih (I.erase c) (by rw [Finset.card_erase_of_mem hc, hI]; rfl) t y ht.2 fun r hr => ?_
          have hrI : r ∈ Set.Icc x y := ⟨hsI.1.trans (ht.1.le.trans hr.1), hr.2⟩
          obtain ⟨c', hc', hr'⟩ := h r hrI
          refine ⟨c', Finset.mem_erase.mpr ⟨?_, hc'⟩, hr'⟩
          rintro rfl
          have := hmax ⟨hrI, hr'⟩
          linarith [ht.1, hr.1]
        have ht : Tendsto (fun t => g t + 2 * n * d) (𝓝[>] s) (𝓝 (g s + 2 * n * d)) :=
          ((hg.tendsto s).mono_left nhdsWithin_le_nhds).add_const _
        exact ge_of_tendsto ht hev
    push_cast
    linarith
section One
variable {H : ℝ → ℝ} {φ : ℕ → ℝ} {K M : ℕ} {m : ℤ} {C : ℕ → Finset (Fin M)} {α a b : Fin M → ℝ} {ε : ℝ}
theorem eps_nonneg (h : ArcData H φ K M m C α a b ε) : 0 ≤ ε := by
  obtain ⟨i, -, k, h1, -⟩ := h.near 0
  exact (abs_nonneg _).trans h1
theorem near_wave (h : ArcData H φ K M m C α a b ε) (θ : ℝ) :
    ∃ i, (C i).Nonempty ∧ (∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε) ∧ |H θ - wave (C i) α θ| ≤ (M + 1) * ε := by
  obtain ⟨i, hi, k, h1, h2⟩ := h.near θ
  refine ⟨i, hi, ⟨k, h1⟩, ?_⟩
  have h3 : H (φ i) = wave (C i) α (φ i) := h.eq i hi
  have h4 := wave_lip (C i) α (θ + k * (2 * Real.pi)) (φ i)
  rw [wave_per] at h4
  have h5 : (M : ℝ) * |θ + k * (2 * Real.pi) - φ i| ≤ M * ε := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  rw [h3] at h2
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
theorem H_abs (h : ArcData H φ K M m C α a b ε) (θ : ℝ) : |H θ| ≤ M + (M + 1) * ε := by
  obtain ⟨i, -, -, h1⟩ := near_wave h θ
  have h2 := wave_abs (C i) α θ
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem H_osc_le (h : ArcData H φ K M m C α a b ε) {x y : ℝ} (hxy : x ≤ y) : |H x - H y| ≤ M * (y - x) + 2 * 2 ^ M * ((M + 1) * ε) := by
  have hcard : (Finset.univ : Finset (Finset (Fin M))).card = 2 ^ M := by simp
  have key : ∀ (C : Finset (Fin M)) (s t : ℝ), s ≤ t → |wave C α s - wave C α t| ≤ M * (t - s) := fun C s t hst => by
    have := wave_lip C α s t
    rwa [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] at this
  have h1 := osc (fun s => H s - M * s) (h.cont.sub (continuous_const.mul continuous_id)) (fun (C : Finset (Fin M)) s => wave C α s - M * s)
    (fun C => (wave_cont C α).sub (continuous_const.mul continuous_id))
    (fun C s t hst => by
      have := abs_le.mp (key C s t hst)
      show wave C α t - M * t ≤ wave C α s - M * s
      linarith [this.1]) ((M + 1) * ε) (2 ^ M) Finset.univ hcard x y hxy
    (fun s _ => by
      obtain ⟨i, -, -, hi⟩ := near_wave h s
      refine ⟨C i, Finset.mem_univ _, ?_⟩
      show |(H s - M * s) - (wave (C i) α s - M * s)| ≤ _
      rwa [sub_sub_sub_cancel_right])
  have h2 := osc (fun s => -H s - M * s) (h.cont.neg.sub (continuous_const.mul continuous_id)) (fun (C : Finset (Fin M)) s => -wave C α s - M * s)
    (fun C => (wave_cont C α).neg.sub (continuous_const.mul continuous_id))
    (fun C s t hst => by
      have := abs_le.mp (key C s t hst)
      show -wave C α t - M * t ≤ -wave C α s - M * s
      linarith [this.2]) ((M + 1) * ε) (2 ^ M) Finset.univ hcard x y hxy
    (fun s _ => by
      obtain ⟨i, -, -, hi⟩ := near_wave h s
      refine ⟨C i, Finset.mem_univ _, ?_⟩
      show |(-H s - M * s) - (-wave (C i) α s - M * s)| ≤ _
      rw [sub_sub_sub_cancel_right, ← neg_sub', abs_neg]
      exact hi)
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith
theorem H_osc (h : ArcData H φ K M m C α a b ε) (x y : ℝ) : |H x - H y| ≤ M * |x - y| + 2 * 2 ^ M * ((M + 1) * ε) := by
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact H_osc_le h hxy
  · rw [abs_sub_comm (H x), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact H_osc_le h hxy
theorem arc_iff (h : ArcData H φ K M m C α a b ε) {a' b' : Fin M → ℝ} {η : ℝ} (hη : 0 < η) (hε : ε ≤ η / 4) (ha : ∀ j, |a j - a' j| ≤ η / 4)
    (hb : ∀ j, |b j - b' j| ≤ η / 4) {ψ : ℝ} {i : ℕ} (hi : (C i).Nonempty) {s : ℤ} (hs : |ψ + s * (2 * Real.pi) - φ i| ≤ η / 4)
    (ha' : ∀ j, ∀ t : ℤ, η ≤ |ψ + t * (2 * Real.pi) - a' j|) (hb' : ∀ j, ∀ t : ℤ, η ≤ |ψ + t * (2 * Real.pi) - b' j|) (j : Fin M) :
    j ∈ C i ↔ ∃ t : ℤ, a' j ≤ ψ + t * (2 * Real.pi) ∧ ψ + t * (2 * Real.pi) ≤ b' j := by
  have h1 := abs_le.mp (ha j)
  have h2 := abs_le.mp (hb j)
  have h3 := abs_le.mp hs
  constructor
  · intro hj
    obtain ⟨t, h4, h5⟩ := h.mem_arc i j hj
    have h6 := ha' j (s + t)
    have h7 := hb' j (s + t)
    refine ⟨s + t, ?_, ?_⟩
    · push_cast at h6 ⊢
      rcases le_abs.mp h6 with h8 | h8 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · push_cast at h7 ⊢
      rcases le_abs.mp h7 with h8 | h8 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · rintro ⟨t, h4, h5⟩
    have h6 := ha' j t
    have h7 := hb' j t
    refine h.arc_mem i hi j (t - s) ?_ ?_
    · push_cast
      rcases le_abs.mp h6 with h8 | h8 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · push_cast
      rcases le_abs.mp h7 with h8 | h8 <;> linarith [h2.1, h2.2, h3.1, h3.2]
theorem recast (h : ArcData H φ K M m C α a b ε) {M₀ : ℕ} {m₀ : ℤ} (hM : M = M₀) (hm : m = m₀) :
    ∃ (C' : ℕ → Finset (Fin M₀)) (α' a' b' : Fin M₀ → ℝ), ArcData H φ K M₀ m₀ C' α' a' b' ε ∧ ∀ i, (C' i).card = (C i).card := by
  subst hM
  subst hm
  exact ⟨C, α, a, b, h, fun _ => rfl⟩
end One
def prog (c : ℝ) : Set ℝ := {z | ∃ t : ℤ, z = c + t * (2 * Real.pi)}
theorem prog_closed (c : ℝ) : IsClosed (prog c) := by
  have h : prog c = (fun z : ℝ => (z - c) / (2 * Real.pi)) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext z
    simp only [prog, Set.mem_ofPred_eq,Set.mem_preimage, Set.mem_range]
    refine exists_congr fun t => ?_
    rw [eq_div_iff Real.two_pi_pos.ne']
    constructor <;> intro h <;> linarith
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)
theorem prog_finite (c : ℝ) : (prog c ∩ Set.Icc 0 (2 * Real.pi)).Finite := by
  refine ((Set.finite_Icc ⌊-c / (2 * Real.pi)⌋ ⌈(2 * Real.pi - c) / (2 * Real.pi)⌉).image (fun t : ℤ => c + t * (2 * Real.pi))).subset ?_
  rintro z ⟨⟨t, rfl⟩, h0, h1⟩
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · have h2 : -c / (2 * Real.pi) ≤ t := by
      rw [div_le_iff₀ Real.two_pi_pos]
      linarith
    exact_mod_cast (Int.floor_le _).trans h2
  · have h2 : (t : ℝ) ≤ (2 * Real.pi - c) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      linarith
    exact_mod_cast h2.trans (Int.le_ceil _)
theorem prog_per (c θ : ℝ) (t : ℤ) : θ ∈ prog c ↔ θ + t * (2 * Real.pi) ∈ prog c := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + t, by push_cast; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨s - t, by push_cast; linarith⟩
def ends {M : ℕ} (a b : Fin M → ℝ) : Set ℝ := ⋃ j, (prog (a j) ∪ prog (b j))
theorem ends_closed {M : ℕ} (a b : Fin M → ℝ) : IsClosed (ends a b) :=
  isClosed_iUnion_of_finite fun j => (prog_closed (a j)).union (prog_closed (b j))
theorem ends_finite {M : ℕ} (a b : Fin M → ℝ) : (ends a b ∩ Set.Icc 0 (2 * Real.pi)).Finite := by
  unfold ends
  rw [Set.iUnion_inter]
  refine Set.finite_iUnion fun j => ?_
  rw [Set.union_inter_distrib_right]
  exact (prog_finite _).union (prog_finite _)
theorem ends_per {M : ℕ} (a b : Fin M → ℝ) (θ : ℝ) (t : ℤ) : θ ∈ ends a b ↔ θ + t * (2 * Real.pi) ∈ ends a b := by
  simp only [ends, Set.mem_iUnion, Set.mem_union]
  exact exists_congr fun j => or_congr (prog_per _ _ t) (prog_per _ _ t)
theorem mem_ends_left {M : ℕ} (a b : Fin M → ℝ) (j : Fin M) (t : ℤ) : a j + t * (2 * Real.pi) ∈ ends a b :=
  Set.mem_iUnion.mpr ⟨j, Or.inl ⟨t, rfl⟩⟩
theorem mem_ends_right {M : ℕ} (a b : Fin M → ℝ) (j : Fin M) (t : ℤ) : b j + t * (2 * Real.pi) ∈ ends a b :=
  Set.mem_iUnion.mpr ⟨j, Or.inr ⟨t, rfl⟩⟩
theorem far_left {M : ℕ} {a b : Fin M → ℝ} {ψ η : ℝ} (h : ∀ z ∈ ends a b, η ≤ |ψ - z|) (j : Fin M) (t : ℤ) : η ≤ |ψ + t * (2 * Real.pi) - a j| := by
  have := h _ (mem_ends_left a b j (-t))
  rwa [show ψ - (a j + ((-t : ℤ) : ℝ) * (2 * Real.pi)) = ψ + t * (2 * Real.pi) - a j by push_cast; ring] at this
theorem far_right {M : ℕ} {a b : Fin M → ℝ} {ψ η : ℝ} (h : ∀ z ∈ ends a b, η ≤ |ψ - z|) (j : Fin M) (t : ℤ) : η ≤ |ψ + t * (2 * Real.pi) - b j| := by
  have := h _ (mem_ends_right a b j (-t))
  rwa [show ψ - (b j + ((-t : ℤ) : ℝ) * (2 * Real.pi)) = ψ + t * (2 * Real.pi) - b j by push_cast; ring] at this
theorem exists_far {Z : Set ℝ} (hZ : IsClosed Z) {θ : ℝ} (h : θ ∉ Z) : ∃ η > (0 : ℝ), ∀ z ∈ Z, η ≤ |θ - z| := by
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl θ h
  refine ⟨η, hη, fun z hz => ?_⟩
  by_contra hlt
  exact hb (show z ∈ Metric.ball θ η by rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact not_le.mp hlt) hz
theorem exists_lim (U : Ultrafilter ℕ) (x : ℕ → ℝ) (B : ℝ) (h : ∀ᶠ k in (U : Filter ℕ), |x k| ≤ B) : ∃ L, Tendsto x U (𝓝 L) := by
  have h1 : ((U.map x : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [le_principal_iff]
    exact h.mono fun k hk => abs_le.mp hk
  obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
  exact ⟨L, hL⟩
theorem unif {U : Filter ℕ} (G : ℕ → ℝ → ℝ) (G' : ℝ → ℝ) (c : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hG : ∀ k x y, |G k x - G k y| ≤ L * |x - y| + c k)
    (hc : Tendsto c U (𝓝 0)) (hlim : ∀ x, Tendsto (fun k => G k x) U (𝓝 (G' x))) (per : ∀ k, Function.Periodic (G k) (2 * Real.pi))
    (per' : Function.Periodic G' (2 * Real.pi)) (hG' : ∀ x y, |G' x - G' y| ≤ L * |x - y|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in U, ∀ θ, |G k θ - G' θ| ≤ η := by
  have hδ : 0 < η / (4 * (L + 1)) := by positivity
  have hLδ : L * (η / (4 * (L + 1))) ≤ η / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).finite_cover_balls hδ
  have h1 : ∀ᶠ k in U, ∀ t ∈ T, |G k t - G' t| < η / 4 := by
    rw [eventually_all_finite hT]
    intro t _
    have := (tendsto_iff_dist_tendsto_zero.mp (hlim t)).eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    simpa [Real.dist_eq] using this
  have h2 : ∀ᶠ k in U, c k < η / 4 := hc.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with k h1 h2 θ
  have hper : Function.Periodic (fun θ => G k θ - G' θ) (2 * Real.pi) := fun x => by
    show G k (x + 2 * Real.pi) - G' (x + 2 * Real.pi) = _
    rw [per k x, per' x]
  obtain ⟨s, hs, hse⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hse' : G k θ - G' θ = G k s - G' s := hse
  rw [hse']
  obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.mp (hcov ⟨hs.1, hs.2.le⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hst
  have h3 : L * |s - t| ≤ η / 4 := (mul_le_mul_of_nonneg_left hst.le hL).trans hLδ
  have h4 := abs_le.mp (hG k s t)
  have h5 := abs_le.mp (hG' s t)
  have h6 := abs_lt.mp (h1 t ht)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
theorem pi_le : Real.pi / 6 ≤ 1 := by linarith [Real.pi_le_four]
def arcsAt{M : ℕ} (a b : Fin M → ℝ) (θ : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun j => ∃ t : ℤ, a j ≤ θ + t * (2 * Real.pi) ∧ θ + t * (2 * Real.pi) ≤ b j
theorem core (K M : ℕ) (m : ℤ) (H : ℕ → ℝ → ℝ) (φ : ℕ → ℕ → ℝ) (C : ℕ → ℕ → Finset (Fin M)) (α a b : ℕ → Fin M → ℝ) (ε : ℕ → ℝ)
    (h : ∀ k, ArcData (H k) (φ k) K M m (C k) (α k) (a k) (b k) (ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (N : ℕ) (α' a' b' : Fin N → ℝ) (H' : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m α' a' b' H' Z S ∧
      ∀ η > (0 : ℝ), ∀ k₀ : ℕ, ∃ k ≥ k₀, (∀ θ, |H k θ - H' θ| ≤ η) ∧
        ∀ i, (C k i).Nonempty → (∀ z ∈ Z, η ≤ |φ k i - z|) → (C k i).card = (S (φ k i)).card := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩
  have hεU : Tendsto ε U (𝓝 0) := hε.mono_left hU
  have hε1 : ∀ᶠ k in (U : Filter ℕ), ε k < 1 := hεU.eventually (gt_mem_nhds one_pos)
  have hαb : ∀ k j, |α k j| ≤ 20 := fun k j => (h k).α_abs j
  have hab : ∀ k j, |a k j| ≤ 21 ∧ |b k j| ≤ 21 := fun k j => by
    have h1 := abs_le.mp (hαb k j)
    have h2 := (h k).lo j
    have h3 := (h k).hi j
    have h4 := (h k).a_le_b j
    have h5 := pi_le
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
  choose α' hα' using fun j => exists_lim U (fun k => α k j) 20 (Eventually.of_forall fun k => hαb k j)
  choose a' ha' using fun j => exists_lim U (fun k => a k j) 21 (Eventually.of_forall fun k => (hab k j).1)
  choose b' hb' using fun j => exists_lim U (fun k => b k j) 21 (Eventually.of_forall fun k => (hab k j).2)
  choose H' hH' using fun θ => exists_lim U (fun k => H k θ) (M + (M + 1) * 1) (hε1.mono fun k hk =>
    (H_abs (h k) θ).trans (by
      have : ((M : ℝ) + 1) * ε k ≤ (M + 1) * 1 := mul_le_mul_of_nonneg_left hk.le (by positivity)
      linarith))
  have hc0 : Tendsto (fun k => ((M : ℝ) + 1) * ε k) U (𝓝 0) := by simpa using hεU.const_mul ((M : ℝ) + 1)
  have hc : Tendsto (fun k => 2 * 2 ^ M * (((M : ℝ) + 1) * ε k)) U (𝓝 0) := by simpa using hc0.const_mul (2 * 2 ^ M : ℝ)
  have hlip : ∀ x y, |H' x - H' y| ≤ M * |x - y| := fun x y => by
    have h1 : Tendsto (fun k => |H k x - H k y|) U (𝓝 |H' x - H' y|) := ((hH' x).sub (hH' y)).abs
    have h2 : Tendsto (fun k => (M : ℝ) * |x - y| + 2 * 2 ^ M * (((M : ℝ) + 1) * ε k)) U (𝓝 (M * |x - y| + 0)) := hc.const_add _
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => H_osc (h k) x y
  have hcont : Continuous H' := by
    refine (LipschitzWith.of_dist_le_mul (K := (M : NNReal)) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hlip x y
  have hper : Function.Periodic H' (2 * Real.pi) := fun x => by
    refine tendsto_nhds_unique (hH' (x + 2 * Real.pi)) ?_
    simpa only [(h _).per x] using hH' x
  have hunif : ∀ η > (0 : ℝ), ∀ᶠ k in (U : Filter ℕ), ∀ θ, |H k θ - H' θ| ≤ η := fun η hη =>
    unif H H' _ M (Nat.cast_nonneg M) (fun k x y => H_osc (h k) x y) hc hH' (fun k => (h k).per) hper hlip hη
  have hclose : ∀ η > (0 : ℝ), ∀ᶠ k in (U : Filter ℕ), ε k ≤ η / 4 ∧ (∀ j, |a k j - a' j| ≤ η / 4) ∧ ∀ j, |b k j - b' j| ≤ η / 4 := fun η hη => by
    have h4 : (0 : ℝ) < η / 4 := by positivity
    have aux : ∀ (x : ℕ → Fin M → ℝ) (x' : Fin M → ℝ), (∀ j, Tendsto (fun k => x k j) U (𝓝 (x' j))) →
        ∀ᶠ k in (U : Filter ℕ), ∀ j, |x k j - x' j| ≤ η / 4 := fun x x' hx => by
      rw [eventually_all]
      intro j
      have := (tendsto_iff_dist_tendsto_zero.mp (hx j)).eventually (gt_mem_nhds h4)
      exact this.mono fun k hk => by rw [← Real.dist_eq]; exact hk.le
    exact (hεU.eventually (gt_mem_nhds h4)).mono (fun k hk => hk.le) |>.and ((aux a a' ha').and (aux b b' hb'))
  have hval : ∀ θ ∉ ends a' b', (arcsAt a' b' θ).Nonempty ∧ H' θ = wave (arcsAt a' b' θ) α' θ := fun θ hθ => by
    obtain ⟨η, hη, hfar⟩ := exists_far (ends_closed a' b') hθ
    have hev : ∀ᶠ k in (U : Filter ℕ), (arcsAt a' b' θ).Nonempty ∧ |H k θ - wave (arcsAt a' b' θ) (α k) θ| ≤ (M + 1) * ε k := by
      filter_upwards [hclose η hη] with k hk
      obtain ⟨i, hi, ⟨s, hs⟩, hw⟩ := near_wave (h k) θ
      have hC : C k i = arcsAt a' b' θ := by
        ext j
        rw [arc_iff (h k) hη hk.1 hk.2.1 hk.2.2 hi (hs.trans hk.1) (far_left hfar) (far_right hfar) j]
        simp [arcsAt]
      rw [← hC]
      exact ⟨hi, hw⟩
    obtain ⟨k, hk⟩ := hev.exists
    refine ⟨hk.1, ?_⟩
    have h1 : Tendsto (fun k => H k θ - wave (arcsAt a' b' θ) (α k) θ) U (𝓝 0) :=
      squeeze_zero_norm' (hev.mono fun k hk => by rw [Real.norm_eq_abs]; exact hk.2) hc0
    have h2 : Tendsto (fun k => wave (arcsAt a' b' θ) (α k) θ) U (𝓝 (wave (arcsAt a' b' θ) α' θ)) := by
      unfold wave
      exact tendsto_finsetSum _ fun j _ => (Real.continuous_cos.tendsto _).comp ((hα' j).const_sub θ)
    have h3 := tendsto_nhds_unique h1 ((hH' θ).sub h2)
    linarith
  let J : Finset (Fin M) := Finset.univ.filter fun j => a' j < b' j
  let ι : Fin J.card ↪ Fin M := (J.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ n, a' (ι n) < b' (ι n) := fun n => (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl n)).2
  have hιs : ∀ j, a' j < b' j → ∃ n, ι n = j := fun j hj => by
    have h1 : j ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    exact h1
  have hover : ∀ θ ∉ ends a' b', arcsAt a' b' θ = (arcsAt (fun n => a' (ι n)) (fun n => b' (ι n)) θ).map ι := fun θ hθ => by
    ext j
    simp only [arcsAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, h1, h2⟩
      have hne : a' j ≠ θ + t * (2 * Real.pi) := fun he => hθ ((ends_per a' b' θ t).mpr (by
        rw [← he]
        simpa using mem_ends_left a' b' j 0))
      obtain ⟨n, rfl⟩ := hιs j ((lt_of_le_of_ne h1 hne).trans_le h2)
      exact ⟨n, ⟨t, h1, h2⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn
  refine ⟨J.card, fun n => α' (ι n), fun n => a' (ι n), fun n => b' (ι n), H', ends a' b', arcsAt (fun n => a' (ι n)) (fun n => b' (ι n)), ?_, ?_⟩
  · refine ⟨ends_finite a' b', fun θ => by simpa using ends_per a' b' θ 1, hι, fun n => ?_, fun n => ?_, fun n => ⟨?_, ?_⟩, hcont, hper, fun θ _ n => ?_,
      fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto' ((hα' (ι n)).sub_const _) (ha' (ι n)) fun k => (h k).lo (ι n)
    · exact le_of_tendsto_of_tendsto' (hb' (ι n)) ((hα' (ι n)).add_const _) fun k => (h k).hi (ι n)
    · simpa using mem_ends_left a' b' (ι n) 0
    · simpa using mem_ends_right a' b' (ι n) 0
    · simp [arcsAt]
    · have h1 := (hval θ hθ).1
      rwa [hover θ hθ, Finset.map_nonempty] at h1
    · have h1 := (hval θ hθ).2
      rw [hover θ hθ] at h1
      unfold wave at h1
      rwa [Finset.sum_map] at h1
    · have h1 : J.card ≤ M := by simpa using Finset.card_le_univ J
      have h2 := (h 0).M_le'
      have h3 : (J.card : ℤ) ≤ M := by exact_mod_cast h1
      exact h3.trans h2
    · refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨k, hk⟩ := (hunif (e / (2 * Real.pi)) (div_pos he Real.two_pi_pos)).exists
      have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), H k θ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (H' θ + e / (2 * Real.pi)) :=
        intervalIntegral.integral_mono Real.two_pi_pos.le ((h k).cont.intervalIntegrable _ _) ((hcont.add continuous_const).intervalIntegrable _ _)
          fun θ => by
            have := (abs_le.mp (hk θ)).2
            show H k θ ≤ H' θ + e / (2 * Real.pi)
            linarith
      rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
      exact (h k).m_le_int.trans h1
  · intro η hη k₀
    have hge : ∀ᶠ k in (U : Filter ℕ), k₀ ≤ k := (eventually_ge_atTop k₀).filter_mono hU
    obtain ⟨k, hk0, hk1, hk2⟩ := (hge.and ((hunif η hη).and (hclose η hη))).exists
    refine ⟨k, hk0, hk1, fun i hi hfar => ?_⟩
    have hnot : φ k i ∉ ends a' b' := fun hmem => by
      have := hfar _ hmem
      rw [sub_self, abs_zero] at this
      linarith
    have hC : C k i = arcsAt a' b' (φ k i) := by
      ext j
      rw [arc_iff (h k) hη hk2.1 hk2.2.1 hk2.2.2 hi (s := 0) (by simp; positivity) (far_left hfar) (far_right hfar) j]
      simp [arcsAt]
    rw [hC, hover _ hnot, Finset.card_map]
end
end Limit
theorem arcLimit : ArcLimit := by
  intro K H φ M m C α a b ε h hε
  obtain ⟨⟨M₀, m₀⟩, hfr⟩ : ∃ c : ℕ × ℤ, ∃ᶠ k in atTop, (M k, m k) = c := by
    by_contra hno
    rw [not_exists] at hno
    have hfin : ((Set.Icc 0 K ×ˢ Set.Icc (-4) (K : ℤ) : Set (ℕ × ℤ))).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    have h1 : ∀ᶠ k in atTop, ∀ c ∈ (Set.Icc 0 K ×ˢ Set.Icc (-4) (K : ℤ) : Set (ℕ × ℤ)), (M k, m k) ≠ c :=
      (eventually_all_finite hfin).mpr fun c _ => not_frequently.mp (hno c)
    obtain ⟨k, hk⟩ := h1.exists
    refine hk (M k, m k) ⟨⟨Nat.zero_le _, (h k).M_le⟩, ?_, (h k).m_le⟩ rfl
    have h2 := (h k).M_le'
    show (-4 : ℤ) ≤ m k
    omega
  obtain ⟨σ, hσ, hσc⟩ := extraction_of_frequently_atTop hfr
  choose C' α' a' b' hdat hcard using fun k => Limit.recast (h (σ k)) (Prod.ext_iff.mp (hσc k)).1 (Prod.ext_iff.mp (hσc k)).2
  obtain ⟨N, α₁, a₁, b₁, H₁, Z, S, hL, hlate⟩ :=
    Limit.core K M₀ m₀ (fun k => H (σ k)) (fun k => φ (σ k)) C' α' a' b' (fun k => ε (σ k)) hdat (hε.comp hσ.tendsto_atTop)
  refine ⟨N, m₀, α₁, a₁, b₁, H₁, Z, S, hL, fun η hη k₀ => ?_⟩
  obtain ⟨k, hk, h1, h2⟩ := hlate η hη k₀
  refine ⟨σ k, hk.trans (hσ.id_le k), h1, fun i hi hfar => ?_⟩
  rw [← hcard k i]
  exact h2 i (Finset.card_pos.mp (by rw [hcard k i]; exact Finset.card_pos.mpr hi)) hfar
end E99Hoop.Corner
end

section -- E99Hoop.Corner.Rows
open scoped EuclideanGeometry
open scoped Classical
namespace E99Hoop.Corner
open E99Hoop.SecOne
noncomputable section
namespace Rows
def rowX (s k : ℕ) : ℝ := 3 + k + (if s % 2 = 0 then 1 / 2 else 0)
def plainPt (ρ : ℝ) (a : ℕ × ℕ) : ℝ × ℝ := (rowX a.1 a.2, ((a.1 : ℝ) + 1) * (√3 / 2 + ρ))
def plainRows (B r : ℕ) (ρ : ℝ) : Finset (ℝ × ℝ) := (Finset.range r ×ˢ Finset.range (B - 6)).image (plainPt ρ)
def lastPt (r : ℕ) (ρ τ : ℝ) (k : ℕ) : ℝ × ℝ := (3 + k * √(1 - τ ^ 2), r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ))
def lastRow (B r : ℕ) (ρ τ : ℝ) : Finset (ℝ × ℝ) := (Finset.range (⌊((B : ℝ) - 6) / √(1 - τ ^ 2)⌋₊ + 1)).image (lastPt r ρ τ)
theorem h_facts : (0.86602 : ℝ) < √3 / 2 ∧ √3 / 2 < 0.86603 ∧ (√3 / 2) * (√3 / 2) = 3 / 4 := ⟨h_gt, h_lt, h_sq⟩
theorem plain_sep {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ × ℕ} (hab : a ≠ b) :
    1 ≤ ((plainPt ρ a).1 - (plainPt ρ b).1) ^ 2 + ((plainPt ρ a).2 - (plainPt ρ b).2) ^ 2 := by
  obtain ⟨h1, -, h2⟩ := h_facts
  obtain ⟨s, k⟩ := a
  obtain ⟨t, l⟩ := b
  wlog hst : s ≤ t generalizing s k t l
  · have := this t l s k hab.symm (by omega)
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by ring
  simp only [plainPt, rowX]
  have e : ((s : ℝ) + 1) * (√3 / 2 + ρ) - ((t : ℝ) + 1) * (√3 / 2 + ρ) = -(((t : ℝ) - s) * (√3 / 2 + ρ)) := by ring
  rw [e, neg_sq, mul_pow]
  have hq : 3 / 4 ≤ (√3 / 2 + ρ) ^ 2 := by nlinarith
  rcases hst.lt_or_eq with h3 | h3
  · rcases (Nat.succ_le_of_lt h3).lt_or_eq with h4 | h4
    · have h5 : (2 : ℝ) ≤ (t : ℝ) - s := by
        have h6 : ((s + 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast h4
        push_cast at h6
        linarith
      have h7 : (4 : ℝ) ≤ ((t : ℝ) - s) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if t % 2 = 0 then 1 / 2 else 0)))]
    · have h5 : ((t : ℝ) - s) ^ 2 = 1 := by
        rw [← h4]
        push_cast
        ring
      rw [h5, one_mul]
      have h6 : 1 / 4 ≤ (3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if t % 2 = 0 then 1 / 2 else 0))) ^ 2 := by
        have key : ∀ x : ℤ, (1 : ℝ) / 4 ≤ ((x : ℝ) + 1 / 2) ^ 2 := by
          intro x
          have h8 : (0 : ℝ) ≤ (x : ℝ) * (x + 1) := by
            have h9 : (0 : ℤ) ≤ x * (x + 1) := by
              rcases le_or_gt 0 x with h10 | h10
              · positivity
              · nlinarith
            exact_mod_cast h9
          nlinarith
        by_cases h7 : s % 2 = 0
        · have h8 : ¬ t % 2 = 0 := by omega
          rw [if_pos h7, if_neg h8]
          have h9 := key ((k : ℤ) - l)
          push_cast at h9
          calc (1 : ℝ) / 4 ≤ _ := h9
            _ = _ := by ring
        · have h8 : t % 2 = 0 := by omega
          rw [if_neg h7, if_pos h8]
          have h9 := key ((l : ℤ) - k)
          push_cast at h9
          calc (1 : ℝ) / 4 ≤ _ := h9
            _ = _ := by ring
      linarith
  · subst h3
    have h4 : (k : ℤ) - l ≠ 0 := by
      intro h5
      exact hab (by rw [show k = l by omega])
    have h5 : (1 : ℝ) ≤ ((k : ℝ) - l) ^ 2 := by
      have h6 : (1 : ℤ) ≤ ((k : ℤ) - l) ^ 2 := by
        have := sq_pos_of_ne_zero h4
        omega
      exact_mod_cast h6
    have h7 : 3 + (k : ℝ) + (if s % 2 = 0 then 1 / 2 else 0) - (3 + (l : ℝ) + (if s % 2 = 0 then 1 / 2 else 0)) = (k : ℝ) - l := by ring
    rw [h7]
    nlinarith [sq_nonneg ((s : ℝ) - s), sq_nonneg (√3 / 2 + ρ)]
theorem plainPt_inj {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (plainPt ρ) := by
  intro a b hab
  by_contra hne
  have h1 := plain_sep hρ hne
  rw [hab] at h1
  norm_num at h1
theorem card_plainRows {B r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : (plainRows B r ρ).card = r * (B - 6) := by
  unfold plainRows
  rw [Finset.card_image_of_injective _ (plainPt_inj hρ), Finset.card_product, Finset.card_range, Finset.card_range]
theorem plain_height {B r : ℕ} {ρ : ℝ} {c : ℝ × ℝ} (hc : c ∈ plainRows B r ρ) : ∃ s < r, c.2 = ((s : ℝ) + 1) * (√3 / 2 + ρ) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨a.1, Finset.mem_range.1 (Finset.mem_product.1 ha).1, rfl⟩
theorem plain_place {B r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ × ℝ} (hc : c ∈ plainRows B r ρ) :
    3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ √3 / 2 + ρ ≤ c.2 ∧ c.2 ≤ r * (√3 / 2 + ρ) ∧ (1 + ρ ≤ c.2 ∨ ∃ k : ℤ, c.1 = k + 1 / 2) := by
  obtain ⟨h1, -, -⟩ := h_facts
  obtain ⟨⟨s, k⟩, ha, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hs, hk⟩ := Finset.mem_product.1 ha
  have hs' : s < r := Finset.mem_range.1 hs
  have hk' : k < B - 6 := Finset.mem_range.1 hk
  have hk2 : (k : ℝ) + 7 ≤ B := by exact_mod_cast (show k + 7 ≤ B by omega)
  have hs2 : (s : ℝ) + 1 ≤ r := by exact_mod_cast hs'
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : (0 : ℝ) ≤ (if s % 2 = 0 then 1 / 2 else 0) ∧ (if s % 2 = 0 then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
  simp only [plainPt, rowX]
  refine ⟨by linarith [hb.1], by linarith [hb.2], by nlinarith, mul_le_mul_of_nonneg_right hs2 (by linarith), ?_⟩
  rcases Nat.eq_zero_or_pos s with h3 | h3
  · right
    refine ⟨3 + k, ?_⟩
    rw [h3]
    push_cast
    simp
  · left
    have h4 : (1 : ℝ) ≤ s := by exact_mod_cast h3
    nlinarith
theorem plain_pattern {B r : ℕ} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : r * (√3 / 2 + ρ) ≤ Y) : Pattern B Y ρ (plainRows B r ρ) := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := plain_place hρ hc
    exact ⟨h1, h2, h3, h4.trans hY, h5⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc'
    exact plain_sep hρ (fun h => hne (by rw [h]))
section Last
variable {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 10)
include hτ0 hτ
theorem vs_facts : √(1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 ∧ 9 / 10 ≤ √(1 - τ ^ 2) ∧ √(1 - τ ^ 2) ≤ 1 - τ ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith
  refine ⟨Real.sq_sqrt h1, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · rw [Real.sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (τ ^ 2)]
theorem last_sep (r : ℕ) (ρ : ℝ) {k l : ℕ} (hkl : k ≠ l) :
    1 ≤ ((lastPt r ρ τ k).1 - (lastPt r ρ τ l).1) ^ 2 + ((lastPt r ρ τ k).2 - (lastPt r ρ τ l).2) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := vs_facts hτ0 hτ
  wlog hkl' : k < l generalizing k l
  · have := this hkl.symm (by omega)
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by ring
  simp only [lastPt]
  set ς := √(1 - τ ^ 2)
  have e : (3 + (k : ℝ) * ς - (3 + (l : ℝ) * ς)) ^ 2 = ((l : ℝ) - k) ^ 2 * ς ^ 2 := by ring
  rw [e]
  rcases (Nat.succ_le_of_lt hkl').lt_or_eq with h4 | h4
  · have h5 : (2 : ℝ) ≤ (l : ℝ) - k := by
      have h6 : ((k + 2 : ℕ) : ℝ) ≤ l := by exact_mod_cast h4
      push_cast at h6
      linarith
    have h7 : (4 : ℝ) ≤ ((l : ℝ) - k) ^ 2 := by nlinarith
    have h8 : (1 : ℝ) / 4 ≤ ς ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ) - (r * (√3 / 2 + ρ) + 1 + ρ + (if l % 2 = 0 then 0 else τ)))]
  · have h5 : ((l : ℝ) - k) ^ 2 = 1 := by
      rw [← h4]
      push_cast
      ring
    have h6 : (r * (√3 / 2 + ρ) + 1 + ρ + (if k % 2 = 0 then 0 else τ) - (r * (√3 / 2 + ρ) + 1 + ρ + (if l % 2 = 0 then 0 else τ))) ^ 2 = τ ^ 2 := by
      by_cases h7 : k % 2 = 0
      · have h8 : ¬ l % 2 = 0 := by omega
        rw [if_pos h7, if_neg h8]
        ring
      · have h8 : l % 2 = 0 := by omega
        rw [if_neg h7, if_pos h8]
        ring
    rw [h5, h6, h1]
    linarith
theorem lastPt_inj (r : ℕ) (ρ : ℝ) : Function.Injective (lastPt r ρ τ) := by
  intro a b hab
  by_contra hne
  have h1 := last_sep hτ0 hτ r ρ hne
  rw [hab] at h1
  norm_num at h1
theorem card_lastRow {B : ℕ} (hB : 6 ≤ B) (r : ℕ) (ρ : ℝ) : ((B : ℝ) - 6) * (1 + τ ^ 2 / 2) ≤ (lastRow B r ρ τ).card := by
  obtain ⟨h1, h2, h3⟩ := vs_facts hτ0 hτ
  unfold lastRow
  rw [Finset.card_image_of_injective _ (lastPt_inj hτ0 hτ r ρ), Finset.card_range]
  push_cast
  have h4 := (Nat.lt_floor_add_one (((B : ℝ) - 6) / √(1 - τ ^ 2))).le
  refine le_trans ?_ h4
  have hB' : (0 : ℝ) ≤ (B : ℝ) - 6 := by
    have : (6 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  rw [le_div_iff₀ (by linarith), mul_assoc]
  have h5 : (1 + τ ^ 2 / 2) * √(1 - τ ^ 2) ≤ 1 := by
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + τ ^ 2 / 2 by positivity)
    nlinarith [sq_nonneg (τ ^ 2)]
  calc ((B : ℝ) - 6) * ((1 + τ ^ 2 / 2) * √(1 - τ ^ 2)) ≤ ((B : ℝ) - 6) * 1 := mul_le_mul_of_nonneg_left h5 hB'
    _ = _ := mul_one _
theorem last_place {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ : ℝ} {c : ℝ × ℝ} (hc : c ∈ lastRow B r ρ τ) :
    3 ≤ c.1 ∧ c.1 ≤ B - 3 ∧ r * (√3 / 2 + ρ) + 1 + ρ ≤ c.2 ∧ c.2 ≤ r * (√3 / 2 + ρ) + 1 + ρ + τ := by
  obtain ⟨h1, h2, h3⟩ := vs_facts hτ0 hτ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  have hB' : (0 : ℝ) ≤ (B : ℝ) - 6 := by
    have : (6 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hk1 : k ≤ ⌊((B : ℝ) - 6) / √(1 - τ ^ 2)⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hk2 : (k : ℝ) ≤ ((B : ℝ) - 6) / √(1 - τ ^ 2) := (Nat.le_floor_iff (div_nonneg hB' (Real.sqrt_nonneg _))).1 hk1
  rw [le_div_iff₀ (by linarith)] at hk2
  simp only [lastPt]
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have : (0 : ℝ) ≤ k * √(1 - τ ^ 2) := by positivity
    linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith
theorem top_pattern {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : r * (√3 / 2 + ρ) + 1 + ρ + τ ≤ Y) :
    Pattern B Y ρ (plainRows B r ρ ∪ lastRow B r ρ τ) := by
  obtain ⟨h1, h1', -⟩ := h_facts
  have hr0 : 0 ≤ r * (√3 / 2 + ρ) := by positivity
  have hmix : ∀ c ∈ plainRows B r ρ, ∀ c' ∈ lastRow B r ρ τ, 1 ≤ (c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2 := by
    intro c hc c' hc'
    have h2 := (plain_place hρ hc).2.2.2.1
    have h3 := (last_place hτ0 hτ hB hc').2.2.1
    nlinarith [sq_nonneg (c.1 - c'.1)]
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨h2, h3, h4, h5, h6⟩ := plain_place hρ hc
      exact ⟨h2, h3, h4, by linarith, h6⟩
    · obtain ⟨h2, h3, h4, h5⟩ := last_place hτ0 hτ hB hc
      exact ⟨h2, h3, by linarith, by linarith, Or.inl (by linarith)⟩
  · rcases Finset.mem_union.1 hc with hc | hc <;> rcases Finset.mem_union.1 hc' with hc' | hc'
    · exact (plain_pattern hρ le_rfl).2 c hc c' hc' hne
    · exact hmix c hc c' hc'
    · have := hmix c' hc' c hc
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc'
      exact last_sep hτ0 hτ r ρ (fun h => hne (by rw [h]))
theorem card_top {B : ℕ} (hB : 6 ≤ B) {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (r : ℝ) * ((B : ℝ) - 6) + ((B : ℝ) - 6) * (1 + τ ^ 2 / 2) ≤ (plainRows B r ρ ∪ lastRow B r ρ τ).card := by
  have hdisj : Disjoint (plainRows B r ρ) (lastRow B r ρ τ) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    have h2 := (plain_place hρ hc).2.2.2.1
    have h3 := (last_place hτ0 hτ hB hc').2.2.1
    linarith
  rw [Finset.card_union_of_disjoint hdisj, card_plainRows hρ]
  have h1 := card_lastRow hτ0 hτ hB r ρ
  push_cast
  rw [Nat.cast_sub hB]
  push_cast
  linarith
end Last
end Rows
end
end E99Hoop.Corner
end

section -- E99Hoop.Corner.StripsThick
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace StripsThick
theorem corner_unique {a a' d w w' : R2d} (hd : d ≠ 0) (hw : 0 < cross d w) (hw' : 0 < cross d w')
    (he : ({a, a + d, a + w, a + d + w} : Finset R2d) = {a', a' + d, a' + w', a' + d + w'}) : a = a' := by
  have h1 : a ∈ ({a', a' + d, a' + w', a' + d + w'} : Finset R2d) := by rw [← he]; simp
  have h2 : a' ∈ ({a, a + d, a + w, a + d + w} : Finset R2d) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hdd := cross_self d
  rcases h1 with h1 | h1 | h1 | h1
  · exact h1
  · rcases h2 with h2 | h2 | h2 | h2
    · exact h2.symm
    · exfalso
      have h3 : d + d = 0 := by
        rw [h2, add_assoc] at h1
        exact left_eq_add.1 h1
      have h4 : (2 : ℝ) • d = 0 := by rw [two_smul]; exact h3
      exact hd ((smul_eq_zero.1 h4).resolve_left two_ne_zero)
    all_goals
      exfalso
      have e1 := congrArg (cross d) h1
      have e2 := congrArg (cross d) h2
      simp only [cross_add_right, hdd] at e1 e2
      linarith
  all_goals
    exfalso
    have e1 := congrArg (cross d) h1
    simp only [cross_add_right, hdd] at e1
    rcases h2 with h2 | h2 | h2 | h2
    · rw [h2] at e1
      linarith
    all_goals
      have e2 := congrArg (cross d) h2
      simp only [cross_add_right, hdd] at e2
      linarith
section Sep
variable {Y : Finset R2d} (hS : Erdos99.IsSeparated Y) (ht : ¬ Erdos99.HasUnitTriangle Y)
include hS ht
theorem dir_ne_zero {q : R2d × R2d} (hq : IsStrip Y q) : q.2 - q.1 ≠ 0 := by
  intro h0
  have h1 := hq.norm_dir hS ht
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1
theorem dart_eq_of_rhombAt {q q' : R2d × R2d} (hq : IsStrip Y q) {l l' : ℕ} (hl : l < hopLen Y q) (hl' : l' < hopLen Y q')
    (hd : q'.2 - q'.1 = q.2 - q.1) (he : rhombAt Y q l = rhombAt Y q' l') : dart Y q l = dart Y q' l' := by
  have h1 := (mids_step hS ht hl).2.2
  have h2 := (mids_step hS ht hl').2.2
  rw [rhombAt_eq q hl, rhombAt_eq q' hl', hd] at he
  rw [hd] at h2
  have h0 : (0 : ℝ) < √3 / 2 := by positivity
  have h3 := corner_unique (dir_ne_zero hS ht hq) (h0.trans h1) (h0.trans h2) he
  refine Prod.ext h3 ?_
  have e1 := dart_sub (X := Y) (p := q) l
  have e2 := dart_sub (X := Y) (p := q') l'
  rw [hd, ← e1, h3] at e2
  exact (sub_left_inj.1 e2).symm
theorem strip_eq_of_dart {q q' : R2d × R2d} (hq : IsStrip Y q) (hq' : IsStrip Y q') {l l' : ℕ} (hl : l ≤ hopLen Y q)
    (hl' : l' ≤ hopLen Y q') (he : dart Y q l = dart Y q' l') : q' = q := by
  have h1 : s((dart Y q l).1, (dart Y q l).2) ∈ stripEdges Y q := mem_stripEdges.2 ⟨l, hl, rfl⟩
  have h2 : s((dart Y q l).1, (dart Y q l).2) ∈ stripEdges Y q' := mem_stripEdges.2 ⟨l', hl', by rw [he]⟩
  have h3 : stripEdges Y q = stripEdges Y q' :=
    (Erdos99.eq_trackOf_of_mem (hq.stripEdges_mem hS ht) h1).trans (Erdos99.eq_trackOf_of_mem (hq'.stripEdges_mem hS ht) h2).symm
  have h4 : s(q'.1, q'.2) ∈ stripEdges Y q := by
    rw [h3]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rcases hq.eq_or_eq_rev hq' h4 with h5 | h5
  · exact h5
  · exfalso
    have e1 := dart_sub (X := Y) (p := q) l
    have e2 := dart_sub (X := Y) (p := q') l'
    rw [← he, e1] at e2
    have e3 := hopEnd_sub (X := Y) q
    rw [h5, revDart_fst, revDart_snd, ← neg_sub (hopEnd Y q).2, e3] at e2
    have h6 : (2 : ℝ) • (q.2 - q.1) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 e2
    exact dir_ne_zero hS ht hq ((smul_eq_zero.1 h6).resolve_left two_ne_zero)
theorem strip_eq_of_rhombAt {q q' : R2d × R2d} (hq : IsStrip Y q) (hq' : IsStrip Y q') {l l' : ℕ} (hl : l < hopLen Y q)
    (hl' : l' < hopLen Y q') (hd : q'.2 - q'.1 = q.2 - q.1) (he : rhombAt Y q l = rhombAt Y q' l') : q' = q :=
  strip_eq_of_dart hS ht hq hq' hl.le hl'.le (dart_eq_of_rhombAt hS ht hq hl hl' hd he)
theorem rhombAt_inj {p : R2d × R2d} (hp : IsStrip Y p) {k k' : ℕ} (hk : k < hopLen Y p) (hk' : k' < hopLen Y p)
    (he : rhombAt Y p k = rhombAt Y p k') : k = k' := by
  have h1 := dart_eq_of_rhombAt hS ht hp hk hk' rfl he
  have h2 : mids Y p k = mids Y p k' := by unfold mids; rw [h1]
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd h2 (mids_ne hS ht h hk'.le)
  · exact h
  · exact absurd h2.symm (mids_ne hS ht h hk.le)
omit hS ht in
theorem rhombAt_mem {p : R2d × R2d} {k : ℕ} (hk : k < hopLen Y p) : rhombAt Y p k ∈ Erdos99.rhombi Y := (leftStep_dart hk).1
theorem exists_crossing {p : R2d × R2d} {k : ℕ} (hk : k < hopLen Y p) :
    ∃ q l, IsStrip Y q ∧ l < hopLen Y q ∧ rhombAt Y p k = rhombAt Y q l ∧ mids Y p (k + 1) - mids Y p k = q.2 - q.1 := by
  have hrs := leftStep_dart hk
  have hrs' := leftStep_turn hrs
  obtain ⟨q, l, hq, hl, hr⟩ := exists_strip_of_leftStep hS ht hrs'
  have hs : dart Y q (l + 1) = ((dart Y p k).1, (dart Y p (k + 1)).1) := LeftStep.unique hS ht (hr ▸ leftStep_dart hl) hrs'
  refine ⟨q, l, hq, hl, ?_, ?_⟩
  · unfold rhombAt
    rw [hr, hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [step_eq p hk, ← dart_sub (X := Y) (p := q) l, hr]
    exact hrs'.2.2.2.2.2.1
theorem crossing_facts {p q : R2d × R2d} (hp : IsStrip Y p) (hq : IsStrip Y q) {k l : ℕ} (hk : k < hopLen Y p) (hl : l < hopLen Y q)
    (he : rhombAt Y p k = rhombAt Y q l) (hd : mids Y p (k + 1) - mids Y p k = q.2 - q.1) :
    mids Y q (l + 1) - mids Y q l = -(p.2 - p.1) ∧ ‖mids Y p k - mids Y q l‖ ≤ 1 ∧ |inner ℝ (p.2 - p.1) (q.2 - q.1)| < 1 / 2 ∧
      stripEdges Y p ≠ stripEdges Y q := by
  have hin : |inner ℝ (p.2 - p.1) (q.2 - q.1)| < 1 / 2 := by rw [← hd]; exact (mids_step hS ht hk).2.1
  have hne : stripEdges Y p ≠ stripEdges Y q := by
    intro h
    rw [abs_inner_eq_one hS ht hp hq h] at hin
    norm_num at hin
  have hrs := leftStep_dart hk
  have hrs' := leftStep_turn hrs
  obtain ⟨q₀, l₀, hq₀, hl₀, hr⟩ := exists_strip_of_leftStep hS ht hrs'
  have hs : dart Y q₀ (l₀ + 1) = ((dart Y p k).1, (dart Y p (k + 1)).1) := LeftStep.unique hS ht (hr ▸ leftStep_dart hl₀) hrs'
  have he₀ : rhombAt Y p k = rhombAt Y q₀ l₀ := by
    unfold rhombAt
    rw [hr, hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd₀ : mids Y p (k + 1) - mids Y p k = q₀.2 - q₀.1 := by
    rw [step_eq p hk, ← dart_sub (X := Y) (p := q₀) l₀, hr]
    exact hrs'.2.2.2.2.2.1
  have hqq : q₀ = q := strip_eq_of_rhombAt hS ht hq hq₀ hl hl₀ (hd₀.symm.trans hd) (he.symm.trans he₀)
  subst hqq
  have hll : l = l₀ := rhombAt_inj hS ht hq hl hl₀ (he.symm.trans he₀)
  subst hll
  refine ⟨?_, ?_, hin, hne⟩
  · rw [step_eq q₀ hl, hr, hs, ← dart_sub (X := Y) (p := p) k]
    abel
  · rw [← dist_eq_norm]
    have h1 := (abs_dist_midpt_le (dart Y p k) hrs.2.1).2
    have h2 := (abs_dist_midpt_le ((dart Y p k).2, (dart Y p (k + 1)).2) hrs'.2.1).1
    have e2 : mids Y q₀ l = midpt ((dart Y p k).2, (dart Y p (k + 1)).2) := by unfold mids; rw [hr]
    rw [e2]
    refine (dist_triangle_right _ _ (dart Y p k).2).trans ?_
    unfold mids
    rw [h1, h2]
    norm_num
theorem rhombAt_unique {p q : R2d × R2d} (hp : IsStrip Y p) (hq : IsStrip Y q) (hne : stripEdges Y p ≠ stripEdges Y q) {k k' l l' : ℕ}
    (hk : k < hopLen Y p) (hk' : k' < hopLen Y p) (hl : l < hopLen Y q) (hl' : l' < hopLen Y q)
    (he : rhombAt Y p k = rhombAt Y q l) (he' : rhombAt Y p k' = rhombAt Y q l') : k = k' ∧ l = l' := by
  have h1 := Erdos99.tracks_cross_at_most_once_of_separated hS ht (hp.stripEdges_mem hS ht) (hq.stripEdges_mem hS ht) hne
  rw [Finset.card_le_one] at h1
  have h2 := h1 (rhombAt Y p k) (Finset.mem_filter.2 ⟨rhombAt_mem hk, crosses_rhombAt p hk, he ▸ crosses_rhombAt q hl⟩)
    (rhombAt Y p k') (Finset.mem_filter.2 ⟨rhombAt_mem hk', crosses_rhombAt p hk', he' ▸ crosses_rhombAt q hl'⟩)
  exact ⟨rhombAt_inj hS ht hp hk hk' h2, rhombAt_inj hS ht hq hl hl' (he.symm.trans (h2.trans he'))⟩
end Sep
section Geo
theorem cross_dir {p : R2d × R2d} {φ : ℝ} (hφ : p.1 - p.2 = J (e φ)) (w : R2d) : cross (p.2 - p.1) w = inner ℝ (e φ) w := by
  have h1 : p.2 - p.1 = -J (e φ) := by rw [← hφ, neg_sub]
  rw [h1, ← inner_J_left, J_neg, J_J, neg_neg]
theorem supportFn_side {X : Finset R2d} {a b : R2d} {φ : ℝ} (hs : IsSide X a b) (hd : b - a = J (e φ)) :
    supportFn (X : Set R2d) (e φ) = inner ℝ (e φ) a ∧ inner ℝ (e φ) b = inner ℝ (e φ) a ∧
      ∀ x ∈ convexHull ℝ (X : Set R2d), inner ℝ (e φ) x ≤ inner ℝ (e φ) a := by
  have key : ∀ x ∈ convexHull ℝ (X : Set R2d), inner ℝ (e φ) x ≤ inner ℝ (e φ) a := by
    intro x hx
    have h1 := cross_nonneg_of_mem_hull hs hx
    rw [hd, ← inner_J_left, J_J, inner_neg_left, inner_sub_right] at h1
    linarith
  have ha : a ∈ (X : Set R2d) := hs.1
  refine ⟨le_antisymm ?_ ?_, ?_, key⟩
  · refine Erdos99Lean.supportFn_le ⟨a, ha⟩ fun x hx => ?_
    rw [real_inner_comm]
    exact key x (subset_convexHull ℝ _ hx)
  · have h1 := Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded ha (e φ)
    rwa [real_inner_comm] at h1
  · have h1 : b = a + J (e φ) := by rw [← hd]; abel
    rw [h1, inner_add_right, inner_J_self, add_zero]
theorem inner_midpt {v : R2d} {p : R2d × R2d} (h : inner ℝ v p.1 = (inner ℝ v p.2 : ℝ)) : inner ℝ v (midpt p) = (inner ℝ v p.2 : ℝ) := by
  unfold midpt
  rw [real_inner_smul_right, inner_add_right, h]
  ring
end Geo
section InRing
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem tan_small : 3 * (tanB R δ + 2) ≤ R - δ - 1 / 2 := by
  linarith [h.tanB_le, h.round.small, h.round.big, h.round.nonneg]
theorem not_bdry_of_cross {p q : R2d × R2d} (hp : IsStrip (core A) p) (hq : IsStrip (core A) q) {k l : ℕ}
    (hk : k < hopLen (core A) p) (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) (hb : Bdry A X p) : ¬ Bdry A X q := by
  intro hb'
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp hq hk hl he hd
  have hτ0 : 0 ≤ tanB R δ := by
    unfold tanB
    have := h.round.nonneg
    positivity
  have h1 := h.tan_le hp hb hk.le
  have h2 := h.tan_le hq hb' hl.le
  have h3 := (h.mids_ring hp k).2.2
  have hmm' : ‖(mids (core A) p k - o) - (mids (core A) q l - o)‖ ≤ 2 := by
    rw [sub_sub_sub_cancel_right]
    linarith
  have h4 := not_both_tangential (hp.norm_dir hS ht) (hq.norm_dir hS ht) hτ0
    (by linarith [h.round.small, h.round.big, h.round.nonneg]) h3 hmm' h1 h2 (tan_small h)
  exact absurd hin (not_lt.2 h4)
omit h in
theorem thick_eq {p : R2d × R2d} {φ : ℝ} (hp : IsConn A X p) (hφ : p.1 - p.2 = J (e φ)) :
    thick A X φ = inner ℝ (e φ) (mids (core A) p (hopLen (core A) p) - mids (core A) p 0) ∧
      supportFn (X : Set R2d) (e φ) = inner ℝ (e φ) (mids (core A) p 0) := by
  obtain ⟨hp0, hs, he⟩ := hp
  have he' : IsSide (diamPoints A) (hopEnd (core A) p).2 (hopEnd (core A) p).1 := he
  have hd : (hopEnd (core A) p).1 - (hopEnd (core A) p).2 = J (e φ) := by
    rw [← neg_sub (hopEnd (core A) p).2, hopEnd_sub, neg_sub, hφ]
  obtain ⟨a1, a2, -⟩ := supportFn_side hs hφ
  obtain ⟨b1, b2, -⟩ := supportFn_side he' hd
  have c1 : inner ℝ (e φ) (mids (core A) p 0) = (inner ℝ (e φ) p.2 : ℝ) := inner_midpt a2
  have c2 : inner ℝ (e φ) (mids (core A) p (hopLen (core A) p)) = (inner ℝ (e φ) (hopEnd (core A) p).2 : ℝ) := by
    unfold mids
    rw [hp0.dart_hopLen]
    exact inner_midpt b2
  unfold thick
  rw [inner_sub_right, a1, b1, c1, c2]
  exact ⟨rfl, rfl⟩
end InRing
end StripsThick
open StripsThick in
theorem stripThick : StripThick := by
  refine ⟨0, fun n A X o R δ h _ p φ hp hφ => ?_⟩
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hp0 := hp.1
  have hb : Bdry A X p := Or.inl (Or.inr hp.2.1)
  have ex : ∀ k, k < hopLen (core A) p → ∃ q, IsStrip (core A) q ∧ ∃ l < hopLen (core A) q,
      rhombAt (core A) p k = rhombAt (core A) q l ∧ mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1 := by
    intro k hk
    obtain ⟨q, l, h1, h2, h3, h4⟩ := exists_crossing hS ht hk
    exact ⟨q, h1, l, h2, h3, h4⟩
  choose! f hf using ex
  have himg : crossSet A X p = (Finset.range (hopLen (core A) p)).image f := by
    ext q
    unfold crossSet
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, -, -, k, hk, l, hl, he, hd⟩
      obtain ⟨g1, l', hl', g2, g3⟩ := hf k hk
      refine ⟨k, Finset.mem_range.2 hk, ?_⟩
      exact strip_eq_of_rhombAt hS ht (mem_innerStrips.1 h1).1 g1 hl hl' (g3.symm.trans hd) (he.symm.trans g2)
    · rintro ⟨k, hk, rfl⟩
      have hk := Finset.mem_range.1 hk
      obtain ⟨g1, l', hl', g2, g3⟩ := hf k hk
      have h1 : f k ∈ innerStrips A X := mem_innerStrips.2 ⟨g1, not_bdry_of_cross h hp0 g1 hk hl' g2 g3 hb⟩
      exact ⟨h1, hp, h1, k, hk, l', hl', g2, g3⟩
  have hinj : Set.InjOn f (Finset.range (hopLen (core A) p) : Set ℕ) := by
    intro k hk k' hk' hkk
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
    obtain ⟨g1, l, hl, g2, g3⟩ := hf k hk
    obtain ⟨-, l', hl', g2', -⟩ := hf k' hk'
    rw [← hkk] at hl' g2'
    exact (rhombAt_unique hS ht hp0 g1 (crossing_facts hS ht hp0 g1 hk hl g2 g3).2.2.2 hk hk' hl hl' g2 g2').1
  refine ⟨?_, ?_, ?_⟩
  · rw [himg, Finset.sum_image hinj, (thick_eq hp hφ).1, ← Finset.sum_range_sub, inner_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [(hf k (Finset.mem_range.1 hk)).2.choose_spec.2.2]
  · intro q hq
    rw [himg] at hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have hk := Finset.mem_range.1 hk
    rw [← (hf k hk).2.choose_spec.2.2, ← E99Hoop.Corner.StripsThick.cross_dir hφ]
    exact (mids_step hS ht hk).2.2
  · rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range]
end E99Hoop.Corner
end

section -- E99Hoop.Corner.Walk
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace WalkAux
theorem exists_lift {n : R2d} (hn : ‖n‖ = 1) (θ : ℝ) {τ : ℝ} (hτ : ‖n - e θ‖ ≤ τ) :
    ∃ D ∈ Set.Ioc (-Real.pi) Real.pi, n = e (θ + D) ∧ |D| ≤ 2 * τ := by
  obtain ⟨β, -, rfl⟩ := exists_e_eq hn
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (β - θ) (-Real.pi)
  have hk' : β - θ + k * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := hk
    rw [zsmul_eq_mul] at h1
    exact ⟨h1.1, by linarith [h1.2]⟩
  refine ⟨β - θ + k * (2 * Real.pi), hk', ?_, ?_⟩
  · rw [show θ + (β - θ + k * (2 * Real.pi)) = β + k * (2 * Real.pi) by ring, e_add_int_two_pi]
  · set D := β - θ + k * (2 * Real.pi) with hD
    have e1 : e β = e (θ + D) := by
      rw [hD, show θ + (β - θ + k * (2 * Real.pi)) = β + k * (2 * Real.pi) by ring, e_add_int_two_pi]
    have h1 : ‖e β - e θ‖ ^ 2 = 2 - 2 * Real.cos D := by
      rw [e1, norm_sub_sq_real, norm_e, norm_e, inner_e_e, show θ + D - θ = D by ring]
      ring
    have h2 : |D| ≤ Real.pi := abs_le.2 ⟨by linarith [hk'.1], hk'.2⟩
    have h4 : 2 / Real.pi ^ 2 * D ^ 2 ≤ 1 - Real.cos D := by
      have h3 := Real.mul_le_sin (x := |D| / 2) (by positivity) (by linarith)
      have h5 : Real.cos D = 1 - 2 * Real.sin (|D| / 2) ^ 2 := by
        rw [← Real.cos_abs D]
        conv_lhs => rw [show |D| = 2 * (|D| / 2) by ring]
        rw [Real.cos_two_mul, Real.cos_sq']
        ring
      have h6 : (2 / Real.pi * (|D| / 2)) ^ 2 ≤ Real.sin (|D| / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have h7 : (2 / Real.pi * (|D| / 2)) ^ 2 = 1 / Real.pi ^ 2 * D ^ 2 := by
        rw [← sq_abs D]
        field_simp
      rw [h7] at h6
      have h8 : 2 / Real.pi ^ 2 * D ^ 2 = 2 * (1 / Real.pi ^ 2 * D ^ 2) := by ring
      rw [h5, h8]
      linarith
    have hpi := Real.pi_pos
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four]
    have h5 : D ^ 2 ≤ (2 * τ) ^ 2 := by
      have h6 : ‖e β - e θ‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
      have h7 : D ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * D ^ 2) := by field_simp
      have h8 : 0 ≤ 1 - Real.cos D := by linarith [Real.cos_le_one D]
      have h9 : D ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos D) := by
        rw [h7]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      nlinarith
    exact abs_le_of_sq_le_sq h5 (by linarith [(norm_nonneg _).trans hτ])
theorem lift_unique {θ D D' : ℝ} (h : D ∈ Set.Ioc (-Real.pi) Real.pi) (h' : D' ∈ Set.Ioc (-Real.pi) Real.pi) (he : e (θ + D) = e (θ + D')) :
    D = D' := by
  obtain ⟨k, hk⟩ := e_eq_iff.1 he
  have h1 : D - D' = k * (2 * Real.pi) := by linarith
  have hpi := Real.pi_pos
  have h2 : (k : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [h.2, h'.1]
  have h3 : (-1 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith [h.1, h'.2]
  have h4 : k = 0 := by
    have h5 : k < 1 := by exact_mod_cast h2
    have h6 : -1 < k := by exact_mod_cast h3
    omega
  rw [h4] at h1
  push_cast at h1
  linarith
theorem exists_walk {X : Finset R2d} {o : R2d} {R δ τ ε : ℝ} (h : NearRound X o R δ) (hunit : ∀ a b, IsSide X a b → dist a b = 1)
    (hτ0 : 0 ≤ τ) (hτ : √(δ / R) ≤ τ) (hτ1 : τ ≤ 1 / 1000) (hR : 100 ≤ R) (hε : 20 * τ ≤ ε) : ∃ v φ, Walk X o R ε v φ := by
  have hR0 := h.pos
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi3 := Real.pi_gt_three
  have hδR0 : 0 ≤ δ / R := div_nonneg h.nonneg hR0.le
  have hδR : δ / R ≤ τ / 1000 := by
    have h1 : δ / R = √(δ / R) ^ 2 := (Real.sq_sqrt hδR0).symm
    rw [h1]
    nlinarith [Real.sqrt_nonneg (δ / R)]
  have hδ : δ = δ / R * R := by field_simp
  have h3 := h.three
  obtain ⟨a₀, ha₀⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨θ, w⟩ := h.exists_angleWalk ha₀
  set v : ℕ → R2d := fun i => (polySucc X)^[i] a₀ with hv
  have hside : ∀ i, IsSide X (v i) (v (i + 1)) := fun i => AngleWalk.isSide h ha₀ i
  have hd1 : ∀ i, ‖v (i + 1) - v i‖ = 1 := by
    intro i
    rw [← dist_eq_norm, dist_comm]
    exact hunit _ _ (hside i)
  have hsd : ∀ i, sideDir (v i) (v (i + 1)) = v (i + 1) - v i := fun i => sideDir_of_unit (hunit _ _ (hside i))
  have hlift : ∀ i, ∃ D ∈ Set.Ioc (-Real.pi) Real.pi, -J (v (i + 1) - v i) = e (θ i + D) ∧ |D| ≤ 2 * (2 * τ) := by
    intro i
    apply exists_lift
    · rw [norm_neg, norm_J, hd1]
    · have h1 := h.norm_dir_sub_le (hside i) (left_mem_segment ℝ _ _)
      have h2 : v i - o = dist (v i) o • e (θ i) := w.polar i
      have h4 : (0 : ℝ) < dist (v i) o := h.dist_corner_pos (hside i).1
      have h5 : ‖v i - o‖⁻¹ • (v i - o) = e (θ i) := by
        rw [← dist_eq_norm, h2, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
      rw [h5, hsd] at h1
      have h6 : -J (v (i + 1) - v i) - e (θ i) = -J (v (i + 1) - v i - J (e (θ i))) := by
        rw [J_sub (v (i + 1) - v i), J_J]
        abel
      rw [h6, norm_neg, norm_J]
      linarith
  choose D hDm hDe hDa using hlift
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (θ 0 + D 0) 0
  rw [zsmul_eq_mul] at hk
  set φ : ℕ → ℝ := fun i => θ i + D i + k * (2 * Real.pi) with hφ
  have heφ : ∀ i, e (φ i) = -J (v (i + 1) - v i) := by
    intro i
    rw [hDe i, hφ]
    exact e_add_int_two_pi _ _
  have hdir : ∀ i, v (i + 1) - v i = J (e (φ i)) := by
    intro i
    rw [heφ i, J_neg, J_J, neg_neg]
  have hperv : ∀ i, v (i + X.card) = v i := by
    intro i
    simp only [hv]
    rw [Function.iterate_add_apply, Erdos99Lean.iterate_card h.conv h.three ha₀]
  have hstepθ : ∀ i, 0 < θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ 1 / 50 := by
    intro i
    refine ⟨sub_pos.2 (w.mono (Nat.lt_succ_self i)), ?_⟩
    have h1 := (w.step h ha₀ i).2
    rw [hunit _ _ (hside i), one_mul] at h1
    by_contra hc
    push Not at hc
    nlinarith
  have hmono : Monotone φ := by
    apply monotone_nat_of_le_succ
    intro i
    have h1 : 0 ≤ cross (v (i + 1) - v i) (v (i + 1 + 1) - v i) := (hside i).2.2.2 _ (hside (i + 1)).2.1
    have h2 : cross (v (i + 1) - v i) (v (i + 1 + 1) - v i) = Real.sin (φ (i + 1) - φ i) := by
      rw [show v (i + 1 + 1) - v i = (v (i + 1 + 1) - v (i + 1)) + (v (i + 1) - v i) by abel, cross_add_right, cross_self, add_zero, hdir i, hdir (i + 1),
        J_e, J_e, cross_e_e]
      congr 1
      ring
    rw [h2] at h1
    have h3 := abs_le.1 (hDa i)
    have h4 := abs_le.1 (hDa (i + 1))
    have h5 := hstepθ i
    by_contra hc
    push Not at hc
    have h6 : φ (i + 1) - φ i = θ (i + 1) - θ i + (D (i + 1) - D i) := by simp only [hφ]; ring
    have h7 := Real.sin_neg_of_neg_of_neg_pi_lt (show φ (i + 1) - φ i < 0 by linarith) (by rw [h6]; linarith [h3.1, h3.2, h4.1, h4.2, h5.1])
    linarith
  refine ⟨v, φ, hside, hdir, hperv, ?_, ?_, ?_, hmono, ?_, ?_, ?_⟩
  · intro i
    have h1 : D (i + X.card) = D i := by
      apply lift_unique (hDm _) (hDm _) (θ := θ i)
      rw [← hDe i]
      have h2 := hDe (i + X.card)
      rw [w.turn i, show i + X.card + 1 = i + 1 + X.card by ring, hperv, hperv, show θ i + 2 * Real.pi + D (i + X.card) = θ i + D (i + X.card) + 2 * Real.pi by ring,
        e_add_two_pi] at h2
      exact h2.symm
    simp only [hφ]
    rw [w.turn i, h1]
    ring
  · intro x hx
    exact AngleWalk.exists_index h ha₀ hx
  · intro i hi j hj hij
    have hmin := Erdos99Lean.polySucc_minimalPeriod h.conv h.three ha₀
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (by rw [hmin]; exact hi)) (Set.mem_Iio.2 (by rw [hmin]; exact hj)) hij
  · intro i j hij hj
    have h1 := w.abs_run_sub_le h ha₀ hunit hij
    have h2 : θ j - θ i ≤ 4 * Real.pi := by
      have h4 := w.mono.monotone hj
      have h5 := w.turn i
      have h6 := w.turn (i + X.card)
      rw [show i + X.card + X.card = i + 2 * X.card by ring] at h6
      linarith
    have h2' : 0 ≤ θ j - θ i := sub_nonneg.2 (w.mono.monotone hij)
    have h4 : |θ j - θ i - ((j : ℝ) - i) / R| ≤ 4 * (δ / R) * (θ j - θ i) := by
      have e1 : θ j - θ i - ((j : ℝ) - i) / R = -((((j : ℝ) - i) - R * (θ j - θ i)) / R) := by field_simp; ring
      rw [e1, abs_neg, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
      calc _ ≤ _ := h1
        _ = _ := by field_simp
    have h5 : 4 * (δ / R) * (θ j - θ i) ≤ 4 * (δ / R) * 16 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := abs_le.1 (hDa i)
    have h7 := abs_le.1 (hDa j)
    have h8 := abs_le.1 (h4.trans h5)
    have h9 : φ j - φ i - ((j : ℝ) - i) / R = θ j - θ i - ((j : ℝ) - i) / R + (D j - D i) := by simp only [hφ]; ring
    rw [h9, abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  · intro i
    have h1 := h.norm_sub_normal_le (hside i) (left_mem_segment ℝ _ _)
    rw [hsd, ← heφ] at h1
    refine h1.trans ?_
    have h2 : √(δ * R) = √(δ / R) * R := by
      rw [show δ * R = δ / R * R ^ 2 by field_simp, Real.sqrt_mul hδR0, Real.sqrt_sq hR0.le]
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  · have h1 := hk.1
    have h2 := hk.2
    simp only [hφ]
    exact ⟨h1, by linarith⟩
end WalkAux
theorem walkExists : WalkExists := by
  intro ε hε
  set τ := min (1 / 1000) (ε / 20) with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ ^ 2, by positivity, 100, fun n A X o R δ h hR hδ => ?_⟩
  refine WalkAux.exists_walk h.nearX (fun a b hs => h.unit hs) hτ0.le ?_ (min_le_left _ _) hR ?_
  · rw [Real.sqrt_le_left hτ0.le, div_le_iff₀ h.R_pos]
    exact hδ
  · have := min_le_right (1 / 1000) (ε / 20)
    linarith
end E99Hoop.Corner
end

section -- E99Hoop.LargeCell.CaseShort
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem ca_abs_cross_le {u z : R2d} (hu : ‖u‖ = 1) : |cross u z| ≤ ‖z‖ := by
  rw [← inner_J_left]
  have := abs_real_inner_le_norm (J u) z
  rwa [norm_J, hu, one_mul] at this
theorem ca_abs_inner_le {u z : R2d} (hu : ‖u‖ = 1) : |(inner ℝ u z : ℝ)| ≤ ‖z‖ := by
  have := abs_real_inner_le_norm u z
  rwa [hu, one_mul] at this
theorem ca_norm_sq {u : R2d} (hu : ‖u‖ = 1) (z : R2d) : ‖z‖ ^ 2 = (inner ℝ u z) ^ 2 + (cross u z) ^ 2 := by
  have h := norm_sq_split z hu
  rw [inner_neg_J, cross_swap, real_inner_comm] at h
  linarith [neg_sq (cross u z)]
theorem ca_num {a b q s t κ c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hκ : κ = c ^ 2 / 1000)
    (ha1 : (1 - κ) ^ 2 ≤ a ^ 2 + q ^ 2) (ha2 : a ^ 2 + q ^ 2 ≤ (1 + κ) ^ 2)
    (hb1 : (1 - κ) ^ 2 ≤ b ^ 2 + q ^ 2) (hb2 : b ^ 2 + q ^ 2 ≤ (1 + κ) ^ 2) (hab : c ≤ b - a)
    (hs1 : q ≤ s) (hs2 : s ≤ κ - q) (ht : (1 - κ) ^ 2 ≤ t ^ 2 + s ^ 2) :
    a ≤ -(49 / 100 * c) ∧ 49 / 100 * c ≤ b ∧ 47 / 100 * c ≤ |t| := by
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hcc : c ^ 2 ≤ 1 := by nlinarith
  have hκ1 : κ ≤ 1 / 1000 := by rw [hκ]; linarith
  have h1 : (b - a) * (b + a) ≤ 4 * κ := by nlinarith
  have h2 : -(4 * κ) ≤ (b - a) * (b + a) := by nlinarith
  have h3 : b + a ≤ c / 200 := by
    by_contra hh
    push Not at hh
    have : c * (c / 200) < (b - a) * (b + a) := by
      have : c * (c / 200) < c * (b + a) := mul_lt_mul_of_pos_left hh hc
      have : c * (b + a) ≤ (b - a) * (b + a) := mul_le_mul_of_nonneg_right hab (by linarith [div_pos hc (by norm_num : (0 : ℝ) < 200)])
      linarith
    rw [hκ] at h1
    nlinarith [sq_pos_of_pos hc]
  have h4 : -(c / 200) ≤ b + a := by
    by_contra hh
    push Not at hh
    have : c * (c / 200) < (b - a) * (-(b + a)) := by
      have h5 : c * (c / 200) < c * (-(b + a)) := mul_lt_mul_of_pos_left (by linarith) hc
      have h6 : c * (-(b + a)) ≤ (b - a) * (-(b + a)) :=
        mul_le_mul_of_nonneg_right hab (by linarith [div_pos hc (by norm_num : (0 : ℝ) < 200)])
      linarith
    rw [hκ] at h2
    nlinarith [sq_pos_of_pos hc]
  have hb : 49 / 100 * c ≤ b := by linarith
  refine ⟨by linarith, hb, ?_⟩
  have hb3 : (49 / 100 * c) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
  have hq1 : |q| ≤ 1 + κ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
  have hsq : |s| ≤ |q| + κ := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le q]
    · linarith [neg_abs_le q]
  have hs3 : s ^ 2 ≤ (|q| + κ) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) hsq 2
  have hs4 : (|q| + κ) ^ 2 ≤ q ^ 2 + 3 * κ := by
    have : (|q| + κ) ^ 2 = q ^ 2 + 2 * |q| * κ + κ ^ 2 := by rw [add_sq, sq_abs]
    rw [this]
    have h8 : |q| * κ ≤ (1 + κ) * κ := mul_le_mul_of_nonneg_right hq1 hκ0.le
    have h9 : κ * κ ≤ 1 / 1000 * κ := mul_le_mul_of_nonneg_right hκ1 hκ0.le
    linarith
  have ht2 : (47 / 100 * c) ^ 2 ≤ t ^ 2 := by
    have h7 : t ^ 2 ≥ (49 / 100 * c) ^ 2 - 7 * κ := by linarith
    rw [hκ] at h7
    nlinarith [sq_pos_of_pos hc]
  rw [← sq_abs t] at ht2
  exact (sq_le_sq₀ (by positivity) (abs_nonneg t)).1 ht2
theorem ca_corner_band {A : Finset R2d} {o : R2d} {R c κ : ℝ} (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) (hκ : κ = c ^ 2 / 1000)
    (hcor : ∀ v ∈ diamPoints A, (1 - κ) * R ≤ dist v o ∧ dist v o ≤ (1 + κ) * R)
    (hpar : ∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set R2d) → ‖(v - o) + (w - o)‖ ≤ κ * R)
    {v w : R2d} (hs : IsEdgeT A v w) (hvw : c * R ≤ dist v w) {u' : R2d} (hu' : ‖sideDir v w - u'‖ ≤ c / 100) :
    inner ℝ u' (v - o) ≤ -(45 / 100 * c * R) ∧ 45 / 100 * c * R ≤ inner ℝ u' (w - o) ∧
      ∀ x ∈ diamPoints A, 45 / 100 * c * R ≤ |(inner ℝ u' (x - o) : ℝ)| := by
  obtain ⟨hv, hw, hne, hleft⟩ := hs
  set u := sideDir v w with hudef
  have hu : ‖u‖ = 1 := norm_sideDir hne
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 / 1000 := by rw [hκ]; nlinarith
  set y : R2d → R2d := fun x => R⁻¹ • (x - o) with hy
  have hyn : ∀ x, ‖y x‖ = dist x o / R := by
    intro x
    simp only [hy]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
    field_simp
  have hyc : ∀ x ∈ diamPoints A, 1 - κ ≤ ‖y x‖ ∧ ‖y x‖ ≤ 1 + κ := by
    intro x hx
    rw [hyn, le_div_iff₀ hR, div_le_iff₀ hR]
    exact hcor x hx
  have hys : ∀ x ∈ diamPoints A, (1 - κ) ^ 2 ≤ (inner ℝ u (y x)) ^ 2 + (cross u (y x)) ^ 2 ∧
      (inner ℝ u (y x)) ^ 2 + (cross u (y x)) ^ 2 ≤ (1 + κ) ^ 2 := by
    intro x hx
    rw [← ca_norm_sq hu]
    exact ⟨pow_le_pow_left₀ (by linarith) (hyc x hx).1 2, pow_le_pow_left₀ (norm_nonneg _) (hyc x hx).2 2⟩
  have hysub : ∀ x x', y x - y x' = R⁻¹ • (x - x') := by
    intro x x'
    simp only [hy]
    module
  have hu_c : ∀ z, cross u z = ‖w - v‖⁻¹ * cross (w - v) z := by
    intro z
    rw [hudef, sideDir, cross_smul_left]
  have hcrossv : ∀ x ∈ diamPoints A, cross u (y v) ≤ cross u (y x) := by
    intro x hx
    have h1 : cross u (y x) = cross u (y v) + cross u (y x - y v) := by rw [← cross_add_right]; congr 1; abel
    rw [h1, hysub, cross_smul_right R⁻¹ u (x - v), hu_c (x - v)]
    have h2 : 0 ≤ cross (w - v) (x - v) := hleft x hx
    have : 0 ≤ R⁻¹ * (‖w - v‖⁻¹ * cross (w - v) (x - v)) := by positivity
    linarith
  have hcw : cross u (y w) = cross u (y v) := by
    have h1 : cross u (y w) = cross u (y v) + cross u (y w - y v) := by rw [← cross_add_right]; congr 1; abel
    rw [h1, hysub, cross_smul_right R⁻¹ u (w - v), hu_c (w - v), cross_self]
    ring
  have hiw : c ≤ inner ℝ u (y w) - inner ℝ u (y v) := by
    rw [← inner_sub_right, hysub, inner_smul_right, ← dist_smul_sideDir hne, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    rw [one_pow, mul_one, inv_mul_eq_div, le_div_iff₀ hR]
    exact hvw
  have key : ∀ x ∈ diamPoints A, inner ℝ u (y v) ≤ -(49 / 100 * c) ∧ 49 / 100 * c ≤ inner ℝ u (y w) ∧ 47 / 100 * c ≤ |(inner ℝ u (y x) : ℝ)| := by
    intro x hx
    obtain ⟨hxA, x', hx'A, hxx'⟩ := Finset.mem_filter.1 hx
    have hx' : x' ∈ diamPoints A := Finset.mem_filter.2 ⟨hx'A, x, hxA, by rw [dist_comm]; exact hxx'⟩
    have h1 : ‖y x + y x'‖ ≤ κ := by
      have : y x + y x' = R⁻¹ • ((x - o) + (x' - o)) := by simp only [hy]; module
      rw [this, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div, div_le_iff₀ hR]
      exact hpar x hxA x' hx'A hxx'
    have h2 := (abs_le.1 ((ca_abs_cross_le (z := y x + y x') hu).trans h1)).2
    rw [cross_add_right] at h2
    have h3 := hcrossv x' hx'
    have hw' := hys w hw
    rw [hcw] at hw'
    exact ca_num hc hc1 hκ (hys v hv).1 (hys v hv).2 hw'.1 hw'.2 hiw (hcrossv x hx) (by linarith) (hys x hx).1
  have hclose : ∀ x ∈ diamPoints A, |(inner ℝ u (y x) : ℝ) - inner ℝ u' (y x)| ≤ 2 / 100 * c := by
    intro x hx
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (hyc x hx).2
    calc ‖u - u'‖ * ‖y x‖ ≤ (c / 100) * (1 + κ) := mul_le_mul hu' this (norm_nonneg _) (by positivity)
      _ ≤ 2 / 100 * c := by nlinarith
  have hsc : ∀ x, (inner ℝ u' (x - o) : ℝ) = R * inner ℝ u' (y x) := by
    intro x
    simp only [hy]
    rw [inner_smul_right, mul_inv_cancel_left₀ hR.ne']
  obtain ⟨k1, k2, -⟩ := key v hv
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [hsc]
    have := (abs_le.1 (hclose v hv)).1
    have h5 : (inner ℝ u' (y v) : ℝ) ≤ -(45 / 100 * c) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hR.le]
  · rw [hsc]
    have := (abs_le.1 (hclose w hw)).2
    have h5 : 45 / 100 * c ≤ (inner ℝ u' (y w) : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hR.le]
  · rw [hsc, abs_mul, abs_of_pos hR]
    have h5 := (key x hx).2.2
    have h6 := abs_sub_abs_le_abs_sub (inner ℝ u (y x) : ℝ) (inner ℝ u' (y x))
    have h7 := hclose x hx
    have h8 : 45 / 100 * c ≤ |(inner ℝ u' (y x) : ℝ)| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hR.le]
noncomputable def caBump (u : R2d) (c : ℝ) (y : R2d) : ℝ := max 0 (min 1 (2 - 5 / c * |(inner ℝ u y : ℝ)|))
theorem caBump_nonneg (u : R2d) (c : ℝ) (y : R2d) : 0 ≤ caBump u c y := le_max_left _ _
theorem caBump_le_one (u : R2d) (c : ℝ) (y : R2d) : caBump u c y ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem caBump_eq_one {u : R2d} {c : ℝ} {y : R2d} (hc : 0 < c) (h : |(inner ℝ u y : ℝ)| ≤ c / 5) : caBump u c y = 1 := by
  have h1 : 5 / c * |(inner ℝ u y : ℝ)| ≤ 1 := by
    calc 5 / c * |(inner ℝ u y : ℝ)| ≤ 5 / c * (c / 5) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp
  unfold caBump
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem caBump_eq_zero {u : R2d} {c : ℝ} {y : R2d} (hc : 0 < c) (h : 2 * c / 5 ≤ |(inner ℝ u y : ℝ)|) : caBump u c y = 0 := by
  have h1 : 2 ≤ 5 / c * |(inner ℝ u y : ℝ)| := by
    calc 2 = 5 / c * (2 * c / 5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  unfold caBump
  exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem caBump_lip {u : R2d} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c) (x y : R2d) : |caBump u c x - caBump u c y| ≤ 5 / c * ‖x - y‖ := by
  unfold caBump
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  have h1 : 2 - 5 / c * |(inner ℝ u x : ℝ)| - (2 - 5 / c * |(inner ℝ u y : ℝ)|) = 5 / c * (|(inner ℝ u y : ℝ)| - |(inner ℝ u x : ℝ)|) := by ring
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 5 / c)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← inner_sub_right, norm_sub_rev]
  exact ca_abs_inner_le hu
variable (S : LexSeq)
theorem ca_inner_pl (k : ℕ) (u : R2d) (p : R2d × R2d) : (inner ℝ u (S.pl k p) : ℝ) = (S.R k)⁻¹ * inner ℝ u (midpt p - S.o k) := by
  unfold LexSeq.pl place
  rw [inner_smul_right]
theorem ca_exists_exc {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {v w : R2d} (hs : IsEdgeT A v w) (hd : dist v w ≠ 1) :
    ∃ X ∈ excCells A, v ∈ X ∧ w ∈ X := by
  have hdart : (v, w) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨lex_diam_core h hs.1, lex_diam_core h hs.2.1⟩, Or.inr hs, edgeT_asymm h hn hs⟩
  obtain ⟨X, ⟨hX, hside⟩, -⟩ := exists_unique_cell h hn hdart
  refine ⟨X, Finset.mem_filter.2 ⟨hX, ?_⟩, hside.1, hside.2.1⟩
  have hadd : (v, w) ∈ addedSides X := mem_addedSides.2 ⟨hside, hd⟩
  rcases wt_cases h (mem_cells.1 hX) with ⟨h0, -, -⟩ | ⟨-, h3, hw⟩
  · rw [h0] at hadd
    exact absurd hadd (Finset.notMem_empty _)
  · rw [hw]
    omega
theorem shortSides : ShortSides S := by
  suffices hmain : ∀ c > 0, c ≤ 1 → ∀ᶠ k in U, ∀ p ∈ edgesT (S.A k), dist p.1 p.2 ≤ c * S.R k by
    intro c hc
    filter_upwards [hmain (min c 1) (lt_min hc one_pos) (min_le_right _ _)] with k hk p hp
    exact (hk p hp).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (S.R_pos k).le)
  intro c hc hc1
  by_contra hno
  rw [not_eventually_U] at hno
  have hno' : ∀ᶠ k in U, ∃ p : R2d × R2d, p ∈ edgesT (S.A k) ∧ c * S.R k < dist p.1 p.2 := by
    filter_upwards [hno] with k hk
    push Not at hk
    exact hk
  obtain ⟨p, hp⟩ := hno'.choice
  have hsph : ∀ᶠ k in U, sideDir (p k).1 (p k).2 ∈ Metric.sphere (0 : R2d) 1 := by
    filter_upwards [hp] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_sideDir (mem_edgesT.1 hk.1).2.2.1
  obtain ⟨u, hu, hlim⟩ := exists_lim_U (isCompact_sphere (0 : R2d) 1) hsph
  rw [mem_sphere_zero_iff_norm] at hu
  have hκ : (0 : ℝ) < c ^ 2 / 1000 := by positivity
  have hnear : ∀ᶠ k in U, ‖sideDir (p k).1 (p k).2 - u‖ ≤ c / 100 := by
    filter_upwards [hlim (Metric.closedBall_mem_nhds u (by positivity : 0 < c / 100))] with k hk
    rw [← dist_eq_norm]
    exact hk
  have htest := S.test (g := caBump u c) (K := 5 / c) (by positivity)
    (fun x => by rw [abs_of_nonneg (caBump_nonneg _ _ _)]; exact caBump_le_one _ _ _) (caBump_lip hu hc) (c / 100) (by positivity)
  have hfalse : ∀ᶠ k in U, False := by
    filter_upwards [hp, hnear, htest, S.corner hκ, S.partner hκ, S.R_ge (10 / c), S.R_ge (100 / c * (Real.pi / (c / 20)))]
      with k hpk hnk ht hcor hpar hR1 hR2
    have hR := S.R_pos k
    have hRc : 10 ≤ c * S.R k := by rwa [div_le_iff₀ hc, mul_comm] at hR1
    have hRc2 : Real.pi / (c / 20) ≤ c / 100 * S.R k := by
      have := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ c / 100)
      calc Real.pi / (c / 20) = c / 100 * (100 / c * (Real.pi / (c / 20))) := by field_simp
        _ ≤ _ := this
    have hs := mem_edgesT.1 hpk.1
    obtain ⟨b1, b2, b3⟩ := ca_corner_band hR hc hc1 rfl hcor hpar hs hpk.2.le hnk
    have hF : ∑ q ∈ edgesT (S.A k), caBump u c (S.pl k q) ≤ c / 100 * S.R k := by
      refine le_trans ?_ hRc2
      have h1 := card_long_sides_le (S.lex k) (S.three k) (ε := c / 20) (by positivity)
      rw [ccwSides_diamPoints] at h1
      refine le_trans ?_ h1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with hl
      · exact caBump_le_one _ _ _
      · refine (caBump_eq_zero hc ?_).le
        have h2 : dist q.1 q.2 ≤ c / 10 * S.R k := by
          push Not at hl
          have : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
          rw [this] at hl
          linarith
        have h3 := b3 q.1 (mem_edgesT.1 hq).1
        have h4 : midpt q - S.o k = (q.1 - S.o k) + (1 / 2 : ℝ) • (q.2 - q.1) := by unfold midpt; module
        have h5 : |(inner ℝ u ((1 / 2 : ℝ) • (q.2 - q.1)) : ℝ)| ≤ c / 20 * S.R k := by
          refine (ca_abs_inner_le hu).trans ?_
          rw [norm_smul, ← dist_eq_norm, dist_comm, Real.norm_of_nonneg (by norm_num)]
          linarith
        have h6 : 4 / 10 * c * S.R k ≤ |(inner ℝ u (midpt q - S.o k) : ℝ)| := by
          rw [h4, inner_add_right]
          have := abs_sub_abs_le_abs_sub (inner ℝ u (q.1 - S.o k) : ℝ) (-inner ℝ u ((1 / 2 : ℝ) • (q.2 - q.1)))
          rw [abs_neg, sub_neg_eq_add] at this
          linarith
        rw [ca_inner_pl, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div, le_div_iff₀ hR]
        linarith
    have hE : 6 / 100 * c * S.R k ≤ ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) := by
      obtain ⟨X, hX, hvX, hwX⟩ := ca_exists_exc (S.lex k) (S.three k) hs (by linarith [hpk.2])
      have hcell := isCell_of_exc hX
      have h1 : ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) ≤
          ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) :=
        Finset.single_le_sum (f := fun X => ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q))
          (fun Y hY => Finset.sum_nonneg fun q _ => mul_nonneg (share_nonneg (S.lex k) (isCell_of_exc hY)) (caBump_nonneg _ _ _)) hX
      refine le_trans ?_ h1
      have h2 := ca_walk hcell.2.1 hcell.three_le (IsCell.card_added_le_one (S.lex k) hcell) (f := fun x => (inner ℝ u (x - S.o k) : ℝ))
        (fun x y => by
          rw [← inner_sub_right, sub_sub_sub_cancel_right, dist_eq_norm]
          exact ca_abs_inner_le hu) hvX hwX (α := -(15 / 100 * c * S.R k)) (β := 15 / 100 * c * S.R k)
        (by linarith) (by linarith)
      set T := (ccwSides X).filter (fun q => -(15 / 100 * c * S.R k) - 1 / 2 ≤ inner ℝ u (midpt q - S.o k) ∧
        inner ℝ u (midpt q - S.o k) ≤ 15 / 100 * c * S.R k + 1 / 2) with hT
      have h3 : ∑ q ∈ T, (1 / 5 : ℝ) ≤ ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q) := by
        refine (Finset.sum_le_sum (g := fun q => share X * caBump u c (S.pl k q)) fun q hq => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun q _ _ => mul_nonneg (share_nonneg (S.lex k) hcell) (caBump_nonneg _ _ _))
        obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.1 hq
        have h4 : caBump u c (S.pl k q) = 1 := by
          refine caBump_eq_one hc ?_
          rw [ca_inner_pl, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div, div_le_iff₀ hR, abs_le]
          constructor <;> linarith
        simp only [h4, mul_one]
        exact fifth_le_share (S.lex k) hX
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      linarith
    have h9 := neg_abs_le (∑ q ∈ edgesT (S.A k), caBump u c (S.pl k q) - ∑ X ∈ excCells (S.A k), ∑ q ∈ ccwSides X, share X * caBump u c (S.pl k q))
    linarith
  exact hfalse.exists.elim fun _ h => h
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Cone
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem et_near_ray {c s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {z : R2d} (hz : |‖z‖ - 1| ≤ s) (h1 : |cross (e c) z| ≤ s)
    (h2 : 0 ≤ inner ℝ (e c) z) : ‖z - e c‖ ≤ 3 * s := by
  have h3 := cross_sq_add_inner_sq (e c) z
  rw [norm_e, one_pow, one_mul] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 hz
  have h6 : cross (e c) z ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h7 := sq_nonneg (cross (e c) z)
  have h8 : (1 - s) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h9 : ‖z‖ ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h10 : 1 - 2 * s ≤ inner ℝ (e c) z := by
    by_contra hn
    push Not at hn
    nlinarith
  have h11 : inner ℝ (e c) z ≤ 1 + s := by
    by_contra hn
    push Not at hn
    nlinarith
  have h12 := norm_sub_sq_real z (e c)
  rw [norm_e, real_inner_comm] at h12
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith
theorem et_sin_pos {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 < cross (e a) (e b) := by
  rw [cross_e_e]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
theorem et_cos_nonneg {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 ≤ inner ℝ (e a) (e b) := by
  rw [inner_e_e, ← Real.cos_neg, neg_sub]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
theorem et_cone_inner {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {z : R2d} (hz : z ∈ cone a b) :
    0 ≤ inner ℝ (e a) z ∧ 0 ≤ inner ℝ (e b) z := by
  have hS := et_sin_pos hab hb
  have hC := et_cos_nonneg hab hb
  have hc := cross_cramer (e a) (e b) z
  have h1 : cross (e a) (e b) * inner ℝ (e a) z = cross z (e b) + cross (e a) z * inner ℝ (e a) (e b) := by
    rw [← inner_smul_right, hc, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e]
    ring
  have h2 : cross (e a) (e b) * inner ℝ (e b) z = cross z (e b) * inner ℝ (e a) (e b) + cross (e a) z := by
    rw [← inner_smul_right, hc, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e,
      real_inner_comm]
    ring
  constructor
  · refine nonneg_of_mul_nonneg_right ?_ hS
    rw [h1]
    exact add_nonneg hz.2.le (mul_nonneg hz.1 hC)
  · refine nonneg_of_mul_nonneg_right ?_ hS
    rw [h2]
    exact add_nonneg (mul_nonneg hz.2.le hC) hz.1
theorem et_abs_cross_sub (u y y' : R2d) (hu : ‖u‖ = 1) : |cross u y - cross u y'| ≤ ‖y - y'‖ := by
  have h : cross u y - cross u y' = cross u (y - y') := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [h]
  have := abs_cross_le u (y - y')
  rwa [hu, one_mul] at this
theorem et_boundary_aux {a b s : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {z z' : R2d}
    (hz : |‖z‖ - 1| ≤ s) (hd : ‖z - z'‖ ≤ s) (h1 : z ∈ cone a b) (h2 : z' ∉ cone a b) :
    ‖z - e a‖ ≤ 3 * s ∨ ‖z - e b‖ ≤ 3 * s := by
  obtain ⟨i1, i2⟩ := et_cone_inner hab hb h1
  by_cases h3 : 0 ≤ cross (e a) z'
  · right
    have h4 : cross z' (e b) ≤ 0 := by
      by_contra hn
      exact h2 ⟨h3, not_le.1 hn⟩
    refine et_near_ray hs0 hs hz ?_ i2
    have h5 := abs_le.1 ((et_abs_cross_sub (e b) z z' (norm_e b)).trans hd)
    have h6 := h1.2
    rw [cross_swap] at h4 h6
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  · left
    push Not at h3
    refine et_near_ray hs0 hs hz ?_ i1
    have h5 := abs_le.1 ((et_abs_cross_sub (e a) z z' (norm_e a)).trans hd)
    have h6 := h1.1
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
theorem cone_boundary {a b s : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {y y' : R2d}
    (hy : |‖y‖ - 1| ≤ s) (hy' : |‖y'‖ - 1| ≤ s) (hd : ‖y - y'‖ ≤ s) (h : ind (cone a b) y ≠ ind (cone a b) y') :
    ‖y - e a‖ ≤ 4 * s ∨ ‖y - e b‖ ≤ 4 * s := by
  by_cases h1 : y ∈ cone a b
  · have h2 : y' ∉ cone a b := fun h2 => h (by rw [ind, ind, if_pos h1, if_pos h2])
    rcases et_boundary_aux hab hb hs0 hs hy hd h1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have h2 : y' ∈ cone a b := by
      by_contra h2
      exact h (by rw [ind, ind, if_neg h1, if_neg h2])
    have hd' : ‖y' - y‖ ≤ s := by rwa [norm_sub_rev]
    have ht : ∀ u : R2d, ‖y' - u‖ ≤ 3 * s → ‖y - u‖ ≤ 4 * s := fun u hu => by
      have : y - u = (y - y') + (y' - u) := by abel
      rw [this]
      linarith [norm_add_le (y - y') (y' - u)]
    exact (et_boundary_aux hab hb hs0 hs hy' hd' h2 h1).imp (ht _) (ht _)
theorem cone_cross_short (S : LexSeq) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ k in U, (((S.st k).filter (fun p => (S.len k p : ℝ) < c * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)))).card : ℝ) ≤ η * S.R k := by
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s > 0, s ≤ η / 3200 ∧ s ≤ 1 / 10 :=
    ⟨min (η / 3200) (1 / 10), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨s, hs0, ?_⟩
  filter_upwards [S.inner_start (r := 1 - s) (by linarith) (η / 4) (by linarith),
    S.inner_end (r := 1 - s) (by linarith) (η / 4) (by linarith), S.pl_st_le hs0,
    S.ball_start (norm_e a) (w := 4 * s) (by linarith), S.ball_start (norm_e b) (w := 4 * s) (by linarith)] with k h1 h2 h3 h4 h5
  have hR := S.R_pos k
  have hsub : (S.st k).filter (fun p => (S.len k p : ℝ) < s * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p))) ⊆
      ((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - s) ∪ (S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - s)) ∪
      ((S.st k).filter (fun p => ‖S.pl k p - e a‖ ≤ 4 * s) ∪ (S.st k).filter (fun p => ‖S.pl k p - e b‖ ≤ 4 * s)) := by
    intro p hp
    obtain ⟨hp0, hl, hne⟩ := Finset.mem_filter.1 hp
    obtain ⟨n1, n2⟩ := h3 p hp0
    simp only [Finset.mem_union, Finset.mem_filter, hp0, true_and]
    by_cases g1 : ‖S.pl k p‖ ≤ 1 - s
    · exact Or.inl (Or.inl g1)
    by_cases g2 : ‖S.pl k (S.fin k p)‖ ≤ 1 - s
    · exact Or.inl (Or.inr g2)
    push Not at g1 g2
    have hd : ‖S.pl k p - S.pl k (S.fin k p)‖ ≤ s :=
      (S.norm_pl_sub_le hp0).trans ((div_le_iff₀ hR).2 hl.le)
    exact Or.inr (cone_boundary hab hb hs0.le hs2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hd hne)
  have hcard : (((S.st k).filter (fun p => (S.len k p : ℝ) < s * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)))).card : ℝ) ≤
      (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - s)).card + ((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - s)).card) +
      (((S.st k).filter (fun p => ‖S.pl k p - e a‖ ≤ 4 * s)).card + ((S.st k).filter (fun p => ‖S.pl k p - e b‖ ≤ 4 * s)).card) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have h8 : s * S.R k ≤ η / 3200 * S.R k := mul_le_mul_of_nonneg_right hs1 hR.le
  linarith
end E99Hoop.LargeC
end

section -- E99Hoop.LargeCell.Family
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
noncomputable section
variable (S : LexSeq)
def spT (k : ℕ) (p : R2d × R2d) (t : ℝ) : R2d := (S.R k)⁻¹ • (midline (dart (core (S.A k)) p) t - S.o k)
theorem sp_midline (k : ℕ) (p : R2d × R2d) (t : ℝ) : midline (dart (core (S.A k)) p) t = S.o k + S.R k • spT S k p t := by
  unfold spT
  rw [smul_smul, mul_inv_cancel₀ (S.R_pos k).ne', one_smul]
  abel
theorem spT_nat (k : ℕ) (p : R2d × R2d) (i : ℕ) : spT S k p i = S.pl k (dart (core (S.A k)) p i) := by
  unfold spT midline LexSeq.pl place
  rw [curve_natCast]
theorem spT_zero (k : ℕ) (p : R2d × R2d) : spT S k p 0 = S.pl k p := by
  have := spT_nat S k p 0
  rwa [Nat.cast_zero] at this
theorem spT_len {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) : spT S k p (S.len k p) = S.pl k (S.fin k p) := by
  unfold LexSeq.len LexSeq.fin
  rw [spT_nat, IsStrip.dart_hopLen (S.mem_st.1 hp)]
theorem sp_cont (k : ℕ) (p : R2d × R2d) : ContinuousOn (spT S k p) (Set.Icc 0 (S.len k p : ℝ)) :=
  ((continuousOn_midline (dart (core (S.A k)) p) (S.len k p)).sub (continuousOn_const (c := S.o k))).const_smul (S.R k)⁻¹
variable {S}
theorem sp_step {k : ℕ} {p : R2d × R2d} {c : R2d} (hc : ‖edir p - c‖ ≤ 1 / 20) {i : ℕ} (hi : i < S.len k p) :
    ‖mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i‖ = 1 ∧
    |inner ℝ c (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i)| < 11 / 20 ∧
    4 / 5 < cross c (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) := by
  obtain ⟨h1, h2, h3⟩ := mids_step (S.sep k) (S.tri k) hi
  set w := mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i
  have e0 : c = edir p - (edir p - c) := by abel
  have e1 : inner ℝ c w = inner ℝ (edir p) w - inner ℝ (edir p - c) w := by rw [← inner_sub_left, ← e0]
  have e2 : cross c w = cross (edir p) w - cross (edir p - c) w := by simp [cross]; ring
  have h4 : |inner ℝ (edir p - c) w| ≤ 1 / 20 := by
    have := abs_real_inner_le_norm (edir p - c) w
    rw [h1, mul_one] at this
    linarith
  have h5 : |cross (edir p - c) w| ≤ 1 / 20 := by
    have := abs_cross_le (edir p - c) w
    rw [h1, mul_one] at this
    linarith
  have h2' : |inner ℝ (edir p) w| < 1 / 2 := h2
  have h3' : √3 / 2 < cross (edir p) w := h3
  have h6 : 1.72 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [abs_le] at h4 h5
  rw [abs_lt] at h2'
  refine ⟨h1, ?_, ?_⟩
  · rw [abs_lt, e1]
    constructor <;> linarith [h2'.1, h2'.2, h4.1, h4.2]
  · rw [e2]
    linarith [h5.2]
theorem sp_mono {k : ℕ} {p : R2d × R2d} {c : R2d} (hc : ‖edir p - c‖ ≤ 1 / 20) {d : R2d}
    (h : ∀ w : R2d, ‖w‖ = 1 → |inner ℝ c w| < 11 / 20 → 4 / 5 < cross c w → 0 < inner ℝ d w) :
    StrictMonoOn (fun t => (inner ℝ d (spT S k p t) : ℝ)) (Set.Icc 0 (S.len k p : ℝ)) := by
  have h1 := strictMonoOn_midline d (dart (core (S.A k)) p) (S.len k p) (fun i hi => by
    obtain ⟨h1, h2, h3⟩ := sp_step hc hi
    exact h _ h1 h2 h3)
  intro s hs t ht hst
  have h2 := h1 hs ht hst
  simp only [sp_midline S, inner_add_right, real_inner_smul_right] at h2
  exact lt_of_mul_lt_mul_left (by linarith) (S.R_pos k).le
theorem sp_height {k : ℕ} {p : R2d × R2d} {c : R2d} (hc : ‖edir p - c‖ ≤ 1 / 20) :
    StrictMonoOn (fun t => cross c (spT S k p t)) (Set.Icc 0 (S.len k p : ℝ)) := by
  have := sp_mono (S := S) (k := k) hc (d := J c) (fun w _ _ h => by rw [inner_J_left]; linarith)
  simpa only [inner_J_left] using this
theorem sp_lip {k : ℕ} {p : R2d × R2d} {c : R2d} (hc : ‖edir p - c‖ ≤ 1 / 20) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S.len k p) :
    |inner ℝ c (spT S k p t) - inner ℝ c (spT S k p s)| ≤ 7 / 10 * (cross c (spT S k p t) - cross c (spT S k p s)) := by
  have h1 := (sp_mono (S := S) (k := k) hc (d := (7 / 10 : ℝ) • J c + c) (fun w _ h1 h2 => by
    rw [inner_add_left, real_inner_smul_left, inner_J_left]
    linarith [(abs_lt.1 h1).1])).monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  have h2 := (sp_mono (S := S) (k := k) hc (d := (7 / 10 : ℝ) • J c - c) (fun w _ h1 h2 => by
    rw [inner_sub_left, real_inner_smul_left, inner_J_left]
    linarith [(abs_lt.1 h1).2])).monotoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_J_left] at h1 h2
  rw [abs_le]
  constructor <;> linarith
theorem sp_meet {k : ℕ} {p q : R2d × R2d} (hp : p ∈ S.st k) (hq : q ∈ S.st k) {c : R2d} (hcp : ‖edir p - c‖ ≤ 1 / 20)
    (hcq : ‖edir q - c‖ ≤ 1 / 20) {s t : ℝ} (hs : s ∈ Set.Icc 0 (S.len k p : ℝ)) (ht : t ∈ Set.Icc 0 (S.len k q : ℝ))
    (h : spT S k p s = spT S k q t) : p = q := by
  have hp' := S.mem_st.1 hp
  have hq' := S.mem_st.1 hq
  have hd : ‖edir p - edir q‖ ≤ 1 / 10 := by
    calc ‖edir p - edir q‖ = ‖(edir p - c) - (edir q - c)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hin : 1 / 2 < inner ℝ (edir p) (edir q) := by
    have h1 := norm_sub_sq_real (edir p) (edir q)
    rw [S.norm_edir hp, S.norm_edir hq] at h1
    nlinarith [norm_nonneg (edir p - edir q)]
  have hm : midline (dart (core (S.A k)) p) s = midline (dart (core (S.A k)) q) t := by rw [sp_midline S, sp_midline S, h]
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := (IsStrip.share_of_meet (S.sep k) (S.tri k) hp' hq' hs ht hm).crosses
  by_cases hT : stripEdges (core (S.A k)) p = stripEdges (core (S.A k)) q
  · have h0 : s(q.1, q.2) ∈ stripEdges (core (S.A k)) p := by
      rw [hT]
      exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
    rcases IsStrip.eq_or_eq_rev hp' hq' h0 with h1 | h1
    · exact h1.symm
    · exfalso
      have : edir q = -edir p := by rw [h1]; exact S.edir_rv k p
      rw [this, inner_neg_right, real_inner_self_eq_norm_sq, S.norm_edir hp] at hin
      norm_num at hin
  · exfalso
    have hadj : (Erdos99.crossingGraph (core (S.A k))).Adj (stripEdges (core (S.A k)) p) (stripEdges (core (S.A k)) q) :=
      ⟨hT, IsStrip.stripEdges_mem (S.sep k) (S.tri k) hp', IsStrip.stripEdges_mem (S.sep k) (S.tri k) hq', Q, hQ, hQ1, hQ2⟩
    have h2 := Erdos99.abs_inner_lt_of_adj (S.sep k) (S.tri k) hadj (e := s(p.2, p.1)) (f := s(q.2, q.1))
      (by rw [Sym2.eq_swap]; exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)
      (by rw [Sym2.eq_swap]; exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)
    rw [Erdos99.abs_inner_dv_mk] at h2
    exact absurd ((le_abs_self _).trans_lt h2) (not_lt.2 hin.le)
theorem sp_exists_u {k : ℕ} {p : R2d × R2d} {c : R2d} (hp : p ∈ S.st k) (hc : ‖edir p - c‖ ≤ 1 / 20) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, cross c (S.pl k p) ≤ x → x ≤ cross c (S.pl k (S.fin k p)) →
      ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross c (spT S k p t) = x ∧ inner ℝ c (spT S k p t) = g x := by
  have hl : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have hf : ContinuousOn (fun t => cross c (spT S k p t)) (Set.Icc 0 (S.len k p : ℝ)) :=
    (continuous_cross_right c).comp_continuousOn (sp_cont S k p)
  have hh : ContinuousOn (fun t => (inner ℝ c (spT S k p t) : ℝ)) (Set.Icc 0 (S.len k p : ℝ)) :=
    (continuous_inner_right c).comp_continuousOn (sp_cont S k p)
  obtain ⟨g, hg, hg1, -, -⟩ := exists_graph_fun hl hf (sp_height hc) hh 0
  refine ⟨g, hg, fun x h1 h2 => ?_⟩
  have h3 := intermediate_value_Icc hl hf
  obtain ⟨t, ht, hx⟩ := h3 (show x ∈ _ by
    simp only [spT_zero, spT_len S hp]
    exact ⟨h1, h2⟩)
  have hx' : cross c (spT S k p t) = x := hx
  exact ⟨t, ht, hx', by rw [← hx']; exact (hg1 t ht).symm⟩
theorem sp_in_step {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ∃ i < S.len k p, (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
  have h1 : 1 ≤ S.len k p := (S.mem_st.1 hp).one_le_hopLen
  rcases param_cases ht.1 ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, h2, h3⟩
  · rcases Nat.eq_or_lt_of_le hi with h2 | h2
    · refine ⟨i - 1, by omega, ?_, ?_⟩
      · exact_mod_cast Nat.sub_le i 1
      · have : i ≤ i - 1 + 1 := by omega
        exact_mod_cast this
    · exact ⟨i, h2, le_rfl, by linarith⟩
  · exact ⟨i, hi, h2.le, h3.le⟩
theorem sp_norm_le {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) {B : ℝ}
    (hB : ∀ p : R2d × R2d, p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ‖spT S k p t‖ ≤ B := by
  obtain ⟨i, hi, h1, h2⟩ := sp_in_step hp ht
  have hm := (S.mem_st.1 hp).mem
  have hb : ∀ j, ‖S.pl k (dart (core (S.A k)) p j)‖ ≤ B := fun j =>
    hB _ (Finset.mem_product.1 (dart_mem hm j)).1 (Finset.mem_product.1 (dart_mem hm j)).2
  have e : spT S k p t = (1 - (t - i)) • S.pl k (dart (core (S.A k)) p i) + (t - i) • S.pl k (dart (core (S.A k)) p (i + 1)) := by
    rw [← spT_nat, ← spT_nat]
    unfold spT midline
    rw [curve_natCast, curve_natCast, curve_of_mem _ h1 h2]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  nlinarith [hb i, hb (i + 1), norm_nonneg (S.pl k (dart (core (S.A k)) p i))]
theorem sp_corner {k : ℕ} {p : R2d × R2d} (hp : p ∈ S.st k) {t : ℝ} (ht : t ∈ Set.Icc 0 (S.len k p : ℝ)) :
    ∃ i ≤ S.len k p, dist (dart (core (S.A k)) p i).1 (midline (dart (core (S.A k)) p) t) ≤ 3 / 2 := by
  obtain ⟨i, hi, h1, h2⟩ := sp_in_step hp ht
  refine ⟨i, hi.le, ?_⟩
  have h3 := (mids_step (S.sep k) (S.tri k) hi).1
  have h4 : midline (dart (core (S.A k)) p) t - mids (core (S.A k)) p i =
      (t - i) • (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) := by
    unfold midline
    rw [curve_of_mem _ h1 h2]
    unfold mids
    abel
  have h5 : mids (core (S.A k)) p i - (dart (core (S.A k)) p i).1 = (1 / 2 : ℝ) • (p.2 - p.1) := by
    rw [← dart_sub (X := core (S.A k)) i]
    unfold mids midpt
    module
  have h6 : ‖p.2 - p.1‖ = 1 := S.norm_edir hp
  rw [dist_comm, dist_eq_norm]
  calc ‖midline (dart (core (S.A k)) p) t - (dart (core (S.A k)) p i).1‖
      = ‖(t - i) • (mids (core (S.A k)) p (i + 1) - mids (core (S.A k)) p i) + (1 / 2 : ℝ) • (p.2 - p.1)‖ := by
        rw [← h4, ← h5]; congr 1; abel
    _ ≤ 3 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, h3, h6, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by norm_num)]
        linarith
theorem sp_pack {X : Finset R2d} (hX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) {c o : R2d} (hc : ‖c‖ = 1) {x v w : ℝ} (hw : 0 ≤ w)
    (hin : ∀ y ∈ X, |cross c (y - o) - x| ≤ 3 / 2 ∧ v - 3 / 2 ≤ inner ℝ c (y - o) ∧ inner ℝ c (y - o) ≤ v + w + 3 / 2) :
    (X.card : ℝ) ≤ 196 * (w + 1) := by
  let f : R2d → ℕ := fun y => ⌊inner ℝ c (y - o) - (v - 3 / 2)⌋₊
  have hmaps : ∀ y ∈ X, f y ∈ Finset.range (⌊w + 3⌋₊ + 1) := by
    intro y hy
    obtain ⟨-, h2, h3⟩ := hin y hy
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)))
  have hfib : ∀ j ∈ Finset.range (⌊w + 3⌋₊ + 1), (X.filter (fun y => f y = j)).card ≤ 49 := by
    intro j _
    let z : R2d := o + ((j : ℝ) + (v - 3 / 2)) • c + x • J c
    have h := Erdos99Lean.card_le_of_separated_ball (X := X.filter (fun y => f y = j))
      (fun p hp q hq => hX p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1) z 3 (by norm_num) (fun y hy => by
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        obtain ⟨h1, h2, h3⟩ := hin y hy1
        have h4 : (j : ℝ) ≤ inner ℝ c (y - o) - (v - 3 / 2) := by
          rw [← hy2]; exact Nat.floor_le (by linarith)
        have h5 : inner ℝ c (y - o) - (v - 3 / 2) < j + 1 := by
          rw [← hy2]; exact Nat.lt_floor_add_one _
        have h6 := dist_sq_frame hc y z
        have hcc : inner ℝ c c = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
        have h7 : inner ℝ c y - inner ℝ c z = inner ℝ c (y - o) - (v - 3 / 2) - j := by
          simp only [z, inner_add_right, real_inner_smul_right, inner_J_self, hcc, inner_sub_right]
          ring
        have h8 : cross c y - cross c z = cross c (y - o) - x := by
          have : cross c (J c) = 1 := by
            rw [← hcc, inner_eq]; simp [cross]
          simp only [z, cross_add_right, cross_smul_right, cross_self, this, sub_eq_add_neg y o]
          have : cross c (-o) = -cross c o := by simp [cross]; ring
          rw [this]
          ring
        rw [h7, h8] at h6
        rw [abs_le] at h1
        have h9 : dist y z ^ 2 < 3 ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h9)
    have h' : ((X.filter (fun y => f y = j)).card : ℝ) ≤ ((49 : ℕ) : ℝ) := h.trans (by norm_num)
    exact_mod_cast h'
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 49 hfib
  rw [Finset.card_range] at h
  have h' : (X.card : ℝ) ≤ ((49 * (⌊w + 3⌋₊ + 1) : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at h'
  have := Nat.floor_le (show 0 ≤ w + 3 by linarith)
  linarith
theorem sp_few {k : ℕ} {c : R2d} (hc1 : ‖c‖ = 1) {F : Finset (R2d × R2d)} (hF : ∀ p ∈ F, p ∈ S.st k ∧ ‖edir p - c‖ ≤ 1 / 20) {x v l : ℝ}
    (hl : 0 ≤ l) (h : ∀ p ∈ F, ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross c (spT S k p t) = x ∧
      v ≤ inner ℝ c (spT S k p t) ∧ inner ℝ c (spT S k p t) ≤ v + l) :
    (F.card : ℝ) ≤ 196 * (l * S.R k + 1) := by
  have hR := S.R_pos k
  have h1 : ∀ p ∈ F, ∃ y : R2d, (∃ i ≤ S.len k p, y = (dart (core (S.A k)) p i).1) ∧ |cross c (y - S.o k) - S.R k * x| ≤ 3 / 2 ∧
      S.R k * v - 3 / 2 ≤ inner ℝ c (y - S.o k) ∧ inner ℝ c (y - S.o k) ≤ S.R k * v + l * S.R k + 3 / 2 := by
    intro p hp
    obtain ⟨t, ht, h1, h2, h3⟩ := h p hp
    obtain ⟨i, hi, hd⟩ := sp_corner (hF p hp).1 ht
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩
    set y := (dart (core (S.A k)) p i).1
    rw [sp_midline S, dist_eq_norm] at hd
    set d := y - (S.o k + S.R k • spT S k p t) with hd'
    have e : y - S.o k = d + S.R k • spT S k p t := by rw [hd']; abel
    have h4 := abs_real_inner_le_norm c d
    have h5 := abs_cross_le c d
    rw [hc1, one_mul] at h4 h5
    have h4' := abs_le.1 (h4.trans hd)
    have h6 := mul_le_mul_of_nonneg_left h2 hR.le
    have h7 := mul_le_mul_of_nonneg_left h3 hR.le
    rw [e, cross_add_right, cross_smul_right, h1, inner_add_right, real_inner_smul_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact h5.trans hd
    · linarith [h4'.1]
    · linarith [h4'.2]
  choose! g hg1 hg2 using h1
  have hinj : Set.InjOn g F := by
    intro p hp q hq he
    obtain ⟨i, hi, hpi⟩ := hg1 p hp
    obtain ⟨j, hj, hqj⟩ := hg1 q hq
    have hp' := hF p hp
    have hq' := hF q hq
    have hmp := Finset.mem_product.1 (dart_mem (S.mem_st.1 hp'.1).mem i)
    have hmq := Finset.mem_product.1 (dart_mem (S.mem_st.1 hq'.1).mem j)
    have e1 : (dart (core (S.A k)) p i).1 = (dart (core (S.A k)) q j).1 := by rw [← hpi, ← hqj, he]
    have e2 : (dart (core (S.A k)) p i).2 = (dart (core (S.A k)) q j).2 := by
      by_contra hne
      have h1 := S.sep k _ hmp.2 _ hmq.2 hne
      have h2 := dart_sub (X := core (S.A k)) (p := p) i
      have h3 := dart_sub (X := core (S.A k)) (p := q) j
      have h4 : (dart (core (S.A k)) p i).2 - (dart (core (S.A k)) q j).2 = (edir p - c) - (edir q - c) := by
        unfold edir
        rw [← h2, ← h3, e1]
        abel
      rw [dist_eq_norm, h4] at h1
      linarith [norm_sub_le (edir p - c) (edir q - c), hp'.2, hq'.2]
    have e3 : dart (core (S.A k)) p i = dart (core (S.A k)) q j := Prod.ext e1 e2
    refine sp_meet hp'.1 hq'.1 hp'.2 hq'.2 (s := i) (t := j) ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩ ⟨Nat.cast_nonneg _, Nat.cast_le.2 hj⟩ ?_
    rw [spT_nat, spT_nat, e3]
  rw [← Finset.card_image_of_injOn hinj]
  refine sp_pack (o := S.o k) (x := S.R k * x) (v := S.R k * v) ?_ hc1 (by positivity) ?_
  · intro y hy z hz hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨i, hi, hpi⟩ := hg1 p hp
    obtain ⟨j, hj, hqj⟩ := hg1 q hq
    refine S.sep k _ ?_ _ ?_ hne
    · rw [hpi]; exact (Finset.mem_product.1 (dart_mem (S.mem_st.1 (hF p hp).1).mem i)).1
    · rw [hqj]; exact (Finset.mem_product.1 (dart_mem (S.mem_st.1 (hF q hq).1).mem j)).1
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    exact hg2 p hp
end
end E99Hoop.LargeC
end
