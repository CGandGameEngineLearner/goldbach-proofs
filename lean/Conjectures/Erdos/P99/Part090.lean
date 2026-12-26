import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part075
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088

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

section -- E99Hoop.Price.CollarGrid
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Price.Col
noncomputable section
theorem isClosed_slab (x : R2d) (φ l a c : ℝ) : IsClosed (slab x φ l a c) := by
  have h1 : Continuous fun z : R2d => (inner ℝ (z - x) (e φ) : ℝ) := (continuous_id.sub continuous_const).inner continuous_const
  have h2 : Continuous fun z : R2d => (inner ℝ (z - x) (e (φ + π / 2)) : ℝ) := (continuous_id.sub continuous_const).inner continuous_const
  exact (isClosed_le h1.abs continuous_const).inter ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))
theorem volume_slab (x : R2d) (φ : ℝ) {l a c : ℝ} (hl : 0 ≤ l) (hac : a ≤ c) : volume.real (slab x φ l a c) = 2 * l * (c - a) := by
  obtain ⟨τ, hτ⟩ := Dens.exists_frame (norm_e (φ + π / 2))
  have h0 : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
    rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]
  have h1 := hτ.expand (e φ)
  rw [h0, zero_smul, add_zero] at h1
  have h2 : |(inner ℝ τ (e φ) : ℝ)| = 1 := by
    have := congrArg norm h1
    rw [norm_smul, hτ.norm_left, norm_e, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  have h3 : ∀ v : R2d, |(inner ℝ v (e φ) : ℝ)| = |(inner ℝ v τ : ℝ)| := by
    intro v
    rw [h1, real_inner_smul_right, abs_mul, h2, one_mul]
  have h4 : (fun p : ℝ × ℝ => x + (p.1 • τ + p.2 • e (φ + π / 2))) ⁻¹' slab x φ l a c = Set.Icc (-l) l ×ˢ Set.Icc a c := by
    ext p
    rw [Set.mem_preimage, slab, Set.mem_ofPred_eq, add_sub_cancel_left, h3, hτ.inner_left, hτ.inner_right, abs_le]
    rfl
  have h5 := (hτ.mp_add x).measure_preimage (isClosed_slab x φ l a c).measurableSet.nullMeasurableSet
  rw [h4, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at h5
  rw [measureReal_def, ← h5, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring
theorem inv_smul_mem_slab {o x z : R2d} {φ l a c R : ℝ} (hR : 0 < R) (h : z ∈ slab (o + R • x) φ (R * l) (R * a) (R * c)) :
    R⁻¹ • (z - o) ∈ slab x φ l a c := by
  have h1 : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR.ne']
    abel
  rw [slab, Set.mem_ofPred_eq, h1, real_inner_smul_left, real_inner_smul_left, abs_mul, abs_of_pos hR] at h
  exact ⟨le_of_mul_le_mul_left h.1 hR, le_of_mul_le_mul_left h.2.1 hR, le_of_mul_le_mul_left h.2.2 hR⟩
theorem exists_round {b t : ℝ} {K : ℕ} (hb : 0 < b) (hK : 0 < K) (h0 : 0 ≤ t) (h1 : t ≤ b) : ∃ m < K, |t - b / K * (m : ℝ)| ≤ b / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < b / K := by positivity
  rcases h1.lt_or_eq with h1 | h1
  · refine ⟨⌊t / (b / K)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hd]
      rwa [mul_div_cancel₀ _ hK'.ne']
    · have h2 := Nat.floor_le (show 0 ≤ t / (b / K) by positivity)
      have h3 := Nat.lt_floor_add_one (t / (b / K))
      rw [le_div_iff₀ hd] at h2
      rw [div_lt_iff₀ hd] at h3
      rw [abs_le]
      constructor <;> nlinarith
  · refine ⟨K - 1, by omega, ?_⟩
    have h2 : ((K - 1 : ℕ) : ℝ) = K - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    have h3 : t - b / K * ((K - 1 : ℕ) : ℝ) = b / K := by
      rw [h2, h1]
      field_simp
      ring
    rw [h3, abs_of_pos hd]
theorem exists_grid {l a c κ : ℝ} (hl : 0 < l) (hac : a < c) (hκ : 0 < κ) : ∃ N : ℕ, ∀ (x : R2d) (φ ρ : ℝ), 0 < ρ → ∃ y : ℕ → R2d,
    (∀ j < N, Metric.closedBall (y j) (κ * ρ) ⊆ slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) ∧
    (∀ j < N, 0 < j → ∃ i < j, dist (y i) (y j) ≤ κ * ρ / 2) ∧
    ∀ z ∈ slab x φ (l * ρ) (a * ρ) (c * ρ), ∃ j < N, dist z (y j) ≤ κ * ρ / 2 := by
  have hb : 0 < c - a := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * l + (c - a)) * 2 / κ)
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hs : 2 * l / K + (c - a) / K ≤ κ / 2 := by
    rw [div_lt_iff₀ hκ] at hK
    rw [← add_div, div_le_iff₀ hK']
    linarith
  have hd1 : 0 < 2 * l / K := by positivity
  have hd2 : 0 < (c - a) / K := by positivity
  have hm1 : ∀ m : ℕ, m < K → 2 * l / K * (m : ℝ) ≤ 2 * l := by
    intro m hm
    have : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    calc 2 * l / K * (m : ℝ) ≤ 2 * l / K * K := mul_le_mul_of_nonneg_left this hd1.le
      _ = 2 * l := div_mul_cancel₀ _ hK'.ne'
  have hm2 : ∀ m : ℕ, m < K → (c - a) / K * (m : ℝ) ≤ c - a := by
    intro m hm
    have : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    calc (c - a) / K * (m : ℝ) ≤ (c - a) / K * K := mul_le_mul_of_nonneg_left this hd2.le
      _ = c - a := div_mul_cancel₀ _ hK'.ne'
  refine ⟨K * K, fun x φ ρ hρ => ?_⟩
  let u : ℕ → ℝ := fun m => (-l + 2 * l / K * (m : ℝ)) * ρ
  let v : ℕ → ℝ := fun m => (a + (c - a) / K * (m : ℝ)) * ρ
  refine ⟨fun j => pt x φ (u (j / K)) (v (j % K)), fun j hj z hz => ?_, fun j hj hj0 => ?_, fun z hz => ?_⟩
  · have h1 : j / K < K := Nat.div_lt_of_lt_mul hj
    have h2 : j % K < K := Nat.mod_lt _ hK0
    rw [Metric.mem_closedBall] at hz
    have h3 := (abs_pos_sub_le x φ _ _).trans hz
    have h4 := (abs_lvl_sub_le x φ _ _).trans hz
    rw [pos_pt] at h3
    rw [lvl_pt] at h4
    rw [abs_le] at h3 h4
    have h9 : 0 ≤ 2 * l / K * ((j / K : ℕ) : ℝ) := by positivity
    have h10 : 0 ≤ (c - a) / K * ((j % K : ℕ) : ℝ) := by positivity
    have h5 : -l * ρ ≤ u (j / K) := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h6 : u (j / K) ≤ l * ρ := mul_le_mul_of_nonneg_right (by linarith [hm1 _ h1]) hρ.le
    have h7 : a * ρ ≤ v (j % K) := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have h8 : v (j % K) ≤ c * ρ := mul_le_mul_of_nonneg_right (by linarith [hm2 _ h2]) hρ.le
    rw [mem_slab, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · by_cases h1 : j % K = 0
    · have h2 : K ≤ j := Nat.le_of_dvd hj0 (Nat.dvd_of_mod_eq_zero h1)
      refine ⟨j - K, by omega, (dist_le_pos_lvl x φ _ _).trans ?_⟩
      have h3 : j / K = (j - K) / K + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel h2, Nat.add_div_right _ hK0]
      have h4 : j % K = (j - K) % K := by
        conv_lhs => rw [← Nat.sub_add_cancel h2, Nat.add_mod_right]
      simp only [pos_pt, lvl_pt]
      rw [h3, h4, sub_self, abs_zero, add_zero]
      have h5 : u ((j - K) / K) - u ((j - K) / K + 1) = -(2 * l / K * ρ) := by
        simp only [u]
        push_cast
        ring
      rw [h5, abs_neg, abs_of_pos (by positivity)]
      nlinarith
    · refine ⟨j - 1, by omega, (dist_le_pos_lvl x φ _ _).trans ?_⟩
      have h2 : j = K * (j / K) + j % K := (Nat.div_add_mod j K).symm
      have h2' := Nat.mod_lt j hK0
      have h6 : j - 1 = j % K - 1 + K * (j / K) := by omega
      have h3 : (j - 1) / K = j / K := by
        rw [h6, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt (by omega), zero_add]
      have h4 : (j - 1) % K = j % K - 1 := by
        conv_lhs => rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [pos_pt, lvl_pt]
      rw [h3, h4, sub_self, abs_zero, zero_add]
      have h5 : v (j % K - 1) - v (j % K) = -((c - a) / K * ρ) := by
        simp only [v]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h5, abs_neg, abs_of_pos (by positivity)]
      nlinarith
  · rw [mem_slab, abs_le] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨m, hm, hm'⟩ := exists_round (b := 2 * l) (t := pos x φ z / ρ + l) (by positivity) hK0
      (by have := (le_div_iff₀ hρ).2 (show -l * ρ ≤ pos x φ z by linarith)
          linarith)
      (by have := (div_le_iff₀ hρ).2 h2
          linarith)
    obtain ⟨m', hn, hn'⟩ := exists_round (b := c - a) (t := lvl x φ z / ρ - a) hb hK0
      (by have := (le_div_iff₀ hρ).2 h3
          linarith)
      (by have := (div_le_iff₀ hρ).2 h4
          linarith)
    have h5 : (K * m + m') / K = m := by
      rw [add_comm, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt hn, zero_add]
    have h6 : (K * m + m') % K = m' := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
    refine ⟨K * m + m', by nlinarith, (dist_le_pos_lvl x φ _ _).trans ?_⟩
    simp only [pos_pt, lvl_pt]
    rw [h5, h6]
    have h7 : pos x φ z - u m = (pos x φ z / ρ + l - 2 * l / K * (m : ℝ)) * ρ := by
      simp only [u]
      field_simp
      ring
    have h8 : lvl x φ z - v m' = (lvl x φ z / ρ - a - (c - a) / K * (m' : ℝ)) * ρ := by
      simp only [v]
      field_simp
      ring
    rw [h7, h8, abs_mul, abs_mul, abs_of_pos hρ, ← add_mul]
    calc _ ≤ κ / 2 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = κ * ρ / 2 := by ring
end
end E99Hoop.Price.Col
end

section -- E99Hoop.Price.PathSum
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
theorem E99Hoop.Wave.hp_C_nonneg (h : Wave θ o Φ P C) : 0 ≤ C := (abs_nonneg _).trans (h.bdd 0 0 (by simp))
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
theorem E99Hoop.Wave.hp_norm_P_le (h : Wave θ o Φ P C) : ‖P‖ ≤ 2 * C := by
  have hC := h.hp_C_nonneg
  have key : ∀ v ∈ latVec θ, ‖v‖ = 1 → |(inner ℝ P (J v) : ℝ)| ≤ C := by
    intro v hv h1
    have h2 := h.frame o (self_mem_unitLattice θ o) (o + v) (add_mem_unitLattice (self_mem_unitLattice θ o) hv)
      (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h1])
    rw [add_sub_cancel_left] at h2
    rw [← h2]
    exact h.bdd _ _ (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h1]; norm_num)
  have h1 := key (e θ) (by simpa using e_mem_latVec θ 0) (norm_e _)
  have h2 := key (e (θ + π / 3)) (by simpa using e_mem_latVec θ 1) (norm_e _)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  set x : ℝ := inner ℝ P (J (e θ)) with hx
  set y : ℝ := inner ℝ P (J (e (θ + π / 3))) with hy
  have h3 : 3 / 4 * ‖P‖ ^ 2 = x ^ 2 - x * y + y ^ 2 := by
    have h4 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h5 := Real.sin_sq_add_cos_sq θ
    have h6 : x = -P 0 * Real.sin θ + P 1 * Real.cos θ := by
      simp only [hx, inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
      ring
    have h7 : y = x / 2 - √3 / 2 * (P 0 * Real.cos θ + P 1 * Real.sin θ) := by
      rw [h6]
      simp only [hy, inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.sin_add, Real.cos_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
    have h8 : ‖P‖ ^ 2 = x ^ 2 + (P 0 * Real.cos θ + P 1 * Real.sin θ) ^ 2 := by
      rw [norm_sq_eq, h6]
      linear_combination (-(P 0 ^ 2) - P 1 ^ 2) * h5
    rw [h8, h7]
    linear_combination (-(P 0 * Real.cos θ + P 1 * Real.sin θ) ^ 2 / 4) * h4
  have h9 : -(x * y) ≤ C * C := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hC
  have h10 : x ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h11 : y ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
theorem E99Hoop.Cut.TopPath.hp_half_le (h : Q.TopPath z m) : ∀ j ≤ m, (j : ℝ) / 2 ≤ Q.ps (z j) - Q.ps (z 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h.forth j (by omega)
    push_cast
    linarith
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
theorem E99Hoop.Cut.TopPath.hp_card_le (h : Q.TopPath z m) : (m : ℝ) ≤ 2 * Q.ℓ := by
  have h1 := h.hp_half_le m le_rfl
  linarith [h.first.1, h.last.2]
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
theorem E99Hoop.Cut.TopPath.hp_frame_le (h : Q.TopPath z m) (hw : Wave Q.θ Q.o Φ P C) {b : ℝ} (hb : b ≤ inner ℝ P (e (Q.φ + π / 2))) :
    b * Q.ℓ - 2 * |b| - 2 * C ≤ ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) := by
  rw [hw.path z m h.site h.step, inner_J_sub Q.z₀ Q.φ]
  have h1 : |(inner ℝ P (e Q.φ) : ℝ)| ≤ 2 * C := by
    have := abs_real_inner_le_norm P (e Q.φ)
    rw [norm_e, mul_one] at this
    exact this.trans hw.hp_norm_P_le
  have h2 := h.level m le_rfl
  have h3 := h.level 0 (Nat.zero_le _)
  have h4 := h.hp_half_le m le_rfl
  have h5 := h.first
  have h6 := h.last
  have h7 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp only [Cut.lv, Cut.ps] at h2 h3 h4 h5 h6
  set a := pos Q.z₀ Q.φ (z m) - pos Q.z₀ Q.φ (z 0) with ha
  set d := lvl Q.z₀ Q.φ (z m) - lvl Q.z₀ Q.φ (z 0) with hd
  have h8 : |d * inner ℝ P (e Q.φ)| ≤ 1 * (2 * C) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h1 (abs_nonneg _) zero_le_one
  have h9 : a * b ≤ a * inner ℝ P (e (Q.φ + π / 2)) := mul_le_mul_of_nonneg_left hb (by linarith)
  have h10 : |(Q.ℓ - a) * b| ≤ 2 * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h11 := (abs_le.1 h8).2
  have h12 := (abs_le.1 h10).2
  linarith
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
theorem E99Hoop.Cut.TopPath.hp_turned_le (h : Q.TopPath z m) (hw : Wave θ o Φ P C) (hω : 0 < tiltDist Q.θ θ) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ 2 * (C / tiltDist Q.θ θ) :=
  hw.turned_path Q.θ Q.o hω z m h.site h.step
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop
open E99Hoop.Price
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
theorem E99Hoop.IsCut.hp_low_sum {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Q : Cut} {E : ℝ} (h : IsCut Y 𝒯 Q E) (hd : IsDelaunay Y 𝒯)
    (hw : Wave θ o Φ P C) (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ 1 / 100) :
    ∃ (z : ℕ → R2d) (m : ℕ), Q.TopPath z m ∧
      |∑ e ∈ Q.lowEdges 𝒯, Φ e.1 e.2 - ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ C * (4 * Q.σ * Q.ℓ + 2 * E) := by
  classical
  obtain ⟨z, m, hz, I, g, hI, hinj, hg, h1, h2⟩ := h.edges
  refine ⟨z, m, hz, ?_⟩
  have hC := hw.hp_C_nonneg
  have hup : Q.up 𝒯 ⊆ 𝒯 := Finset.filter_subset _ _
  have hlen : ∀ e ∈ Q.lowEdges 𝒯, |Φ e.1 e.2| ≤ C := by
    intro e he
    obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (hd.mem_bdry hup).1 (Finset.mem_filter.1 he).1
    exact hw.bdd _ _ ((Finset.mem_filter.1 hT).2.1.dist_le_two hTd.ha hTd.hb)
  have himg : I.image g ⊆ Q.lowEdges 𝒯 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    exact (hg j hj).1
  have e1 : ∑ e ∈ Q.lowEdges 𝒯, Φ e.1 e.2 = ∑ e ∈ Q.lowEdges 𝒯 \ I.image g, Φ e.1 e.2 + ∑ j ∈ I, Φ (g j).1 (g j).2 := by
    rw [← Finset.sum_sdiff himg, Finset.sum_image hinj]
  have e2 : ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) =
      ∑ j ∈ Finset.range m \ I, Φ (z j) (z (j + 1)) + ∑ j ∈ I, Φ (z j) (z (j + 1)) := (Finset.sum_sdiff hI).symm
  have b1 : |∑ e ∈ Q.lowEdges 𝒯 \ I.image g, Φ e.1 e.2| ≤ C * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun e he => hlen e (Finset.mem_sdiff.1 he).1).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := Finset.card_sdiff_add_card_eq_card himg
    rw [Finset.card_image_of_injOn hinj] at h3
    have h4 : ((Q.lowEdges 𝒯 \ I.image g).card : ℝ) + I.card = (Q.lowEdges 𝒯).card := by exact_mod_cast h3
    linarith
  have b2 : |∑ j ∈ Finset.range m \ I, Φ (z j) (z (j + 1))| ≤ C * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun j hj => ?_).trans ?_)
    · exact hw.bdd _ _ (by rw [hz.step j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)]; norm_num)
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := Finset.card_sdiff_add_card_eq_card hI
    rw [Finset.card_range] at h3
    have h4 : ((Finset.range m \ I).card : ℝ) + I.card = m := by exact_mod_cast h3
    linarith
  have b3 : |∑ j ∈ I, (Φ (g j).1 (g j).2 - Φ (z j) (z (j + 1)))| ≤ C * (4 * Q.σ * Q.ℓ) := by
    have h5 : ∀ j ∈ I, |Φ (g j).1 (g j).2 - Φ (z j) (z (j + 1))| ≤ C * (2 * Q.σ) := by
      intro j hj
      obtain ⟨-, h6, h7⟩ := hg j hj
      have h8 := hz.step j (Finset.mem_range.1 (hI hj))
      have h9 : |dist (g j).1 (g j).2 - dist (z j) (z (j + 1))| ≤ dist (g j).1 (z j) + dist (g j).2 (z (j + 1)) := dist_dist_dist_le _ _ _ _
      rw [h8] at h9
      have h10 := abs_le.1 h9
      refine (hw.lip _ _ _ _ ⟨by linarith, by linarith⟩ (by rw [h8]; norm_num)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h5).trans ?_)
    rw [nsmul_eq_mul]
    have h6 : (I.card : ℝ) ≤ 2 * Q.ℓ := by
      have : I.card ≤ m := by simpa using Finset.card_le_card hI
      exact (Nat.cast_le.2 this).trans hz.hp_card_le
    calc (I.card : ℝ) * (C * (2 * Q.σ)) ≤ 2 * Q.ℓ * (C * (2 * Q.σ)) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = C * (4 * Q.σ * Q.ℓ) := by ring
  rw [Finset.sum_sub_distrib] at b3
  rw [e1, e2, abs_le]
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 b3
  constructor <;> linarith
end
namespace E99Hoop.Price
noncomputable section
variable {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ}
variable {Q : Cut} {z : ℕ → R2d} {m : ℕ}
end
end E99Hoop.Price
end

section -- E99Hoop.Price.RimSides
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {𝒯 : Finset (Finset R2d)}
theorem mid_eq (a b : R2d) : midpoint ℝ a b = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b := by
  rw [midpoint_eq_smul_add, smul_add]
  norm_num
end E99Hoop.Price
section
open E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {𝒯 : Finset (Finset R2d)}
theorem E99Hoop.Hoop.hp_exists_left (h : Hoop A k v) (hd : IsDelaunay A 𝒯) (i : ZMod k) : ∃ T ∈ 𝒯, ∃ d, TriOf T (v i) (v (i + 1)) d := by
  set m := midpoint ℝ (v i) (v (i + 1)) with hm
  have hseg : m ∈ segment ℝ (v i) (v (i + 1)) := midpoint_mem_segment _ _
  have hf := h.segment_subset_frontier i hseg
  have hK : IsClosed (convexHull ℝ (A : Set R2d)) := (A.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨T, hT, hmT⟩ := hd.exists_mem (hK.frontier_subset hf)
  have hTA : (T : Set R2d) ⊆ A := Finset.coe_subset.2 (hd.triple T hT).1
  obtain ⟨a, b, c, h0⟩ := hd.exists_triOf hT
  have hdm : dist m (v i) = 1 / 2 := by
    rw [hm, dist_midpoint_left, h.side i]
    norm_num
  have hmA : m ∉ T := by
    intro hmem
    have h1 := h.sep m (hTA (Finset.mem_coe.2 hmem)) (v i) (h.mem i) (fun h2 => by rw [h2, dist_self] at hdm; norm_num at hdm)
    rw [hdm] at h1
    norm_num at h1
  obtain ⟨p, q, r, l, h1, hl0, hl1, hx⟩ := h0.exists_edge hmT (fun hi => hf.2 (interior_mono (convexHull_mono hTA) hi)) hmA
  have hmem : ∀ {x}, x ∈ T → x ∈ A := fun hx => Finset.mem_coe.1 (hTA (Finset.mem_coe.2 hx))
  have o0 : ori (v i) (v (i + 1)) m = 0 := by
    rw [hm, mid_eq, ori_comb2 _ _ _ _ (by ring), ori_left, ori_right]
    ring
  have op : 0 ≤ ori (v i) (v (i + 1)) p := h.left_nonneg i (hmem h1.ha)
  have oq : 0 ≤ ori (v i) (v (i + 1)) q := h.left_nonneg i (hmem h1.hb)
  have or' : 0 ≤ ori (v i) (v (i + 1)) r := h.left_nonneg i (hmem h1.hc)
  rw [hx, ori_comb2 _ _ _ _ (by ring)] at o0
  have t1 : 0 ≤ (1 - l) * ori (v i) (v (i + 1)) p := mul_nonneg (by linarith) op
  have t2 : 0 ≤ l * ori (v i) (v (i + 1)) q := mul_nonneg hl0.le oq
  have p0 : ori (v i) (v (i + 1)) p = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t1)).resolve_left (by linarith)
  have q0 : ori (v i) (v (i + 1)) q = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t2)).resolve_left hl0.ne'
  have key : ∀ x ∈ A, ori (v i) (v (i + 1)) x = 0 → x = v i ∨ x = v (i + 1) := by
    intro x hx h2
    by_contra h3
    rw [not_or] at h3
    exact (h.left i x hx h3.1 h3.2).ne' h2
  have hpq := (ne_of_ori_pos h1.2).1
  rcases key p (hmem h1.ha) p0 with e1 | e1 <;> rcases key q (hmem h1.hb) q0 with e2 | e2
  · exact absurd (e1.trans e2.symm) hpq
  · exact ⟨T, hT, r, by rw [← e1, ← e2]; exact h1⟩
  · exfalso
    have h4 := h1.2
    rw [e1, e2, ori_swap] at h4
    linarith
  · exact absurd (e1.trans e2.symm) hpq
end
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {𝒯 : Finset (Finset R2d)}
end E99Hoop.Price
section
open E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {𝒯 : Finset (Finset R2d)}
theorem E99Hoop.Hoop.hp_eq_side (h : Hoop A k v) {a b : R2d} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hl : ∀ y ∈ convexHull ℝ (A : Set R2d), 0 ≤ ori a b y) : ∃ i, a = v i ∧ b = v (i + 1) := by
  have hsub := subset_convexHull ℝ (A : Set R2d)
  have hf : a ∈ frontier (convexHull ℝ (A : Set R2d)) := by
    refine ⟨subset_closure (hsub (Finset.mem_coe.2 ha)), fun hi => ?_⟩
    have := ori_pos_of_mem_interior hab hl hi
    rw [ori_left] at this
    exact lt_irrefl _ this
  obtain ⟨i, hi⟩ := h.corner_of_frontier ha hf
  refine ⟨i, hi.symm, ?_⟩
  by_contra hne
  have h1 := h.left i b hb (by rw [hi]; exact hab.symm) hne
  have h2 := hl _ (hsub (Finset.mem_coe.2 (h.mem (i + 1))))
  rw [← hi, ori, cross_swap] at h2
  linarith
end
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {𝒯 : Finset (Finset R2d)}
structure Window (A : Finset R2d) (z₀ : R2d) (φ L D U : ℝ) : Prop where
  sub : slab z₀ φ L (-D) (-U) ⊆ hull A
  lt : U + 4 ≤ D
theorem continuous_pos (z₀ : R2d) (φ : ℝ) : Continuous (pos z₀ φ) := by
  unfold pos
  fun_prop
theorem continuous_lvl (z₀ : R2d) (φ : ℝ) : Continuous (lvl z₀ φ) := by
  unfold lvl
  fun_prop
theorem cross_pos_lvl (z₀ : R2d) (φ : ℝ) (a b q : R2d) : cross (b - a) (q - a) =
    (pos z₀ φ b - pos z₀ φ a) * (lvl z₀ φ q - lvl z₀ φ a) - (lvl z₀ φ b - lvl z₀ φ a) * (pos z₀ φ q - pos z₀ φ a) := by
  simp only [pos_eq, lvl_eq, cross, PiLp.sub_apply]
  linear_combination (-(b 0 - a 0) * (q 1 - a 1) + (b 1 - a 1) * (q 0 - a 0)) * Real.sin_sq_add_cos_sq φ
namespace Window
variable {z₀ : R2d} {φ L D U : ℝ}
theorem upper (W : Window A z₀ φ L D U) {z : R2d} (hz : z ∈ frontier (hull A)) (h1 : |pos z₀ φ z| < L) (h2 : -D < lvl z₀ φ z) :
    -U ≤ lvl z₀ φ z := by
  by_contra h3
  rw [not_le] at h3
  have ho : IsOpen {z | |pos z₀ φ z| < L ∧ -D < lvl z₀ φ z ∧ lvl z₀ φ z < -U} :=
    (isOpen_lt (continuous_pos z₀ φ).abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_lvl z₀ φ)).inter (isOpen_lt (continuous_lvl z₀ φ) continuous_const))
  exact hz.2 (interior_maximal (show {z | |pos z₀ φ z| < L ∧ -D < lvl z₀ φ z ∧ lvl z₀ φ z < -U} ⊆ hull A from fun x hx => W.sub ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) ho ⟨h1, h2, h3⟩)
theorem pos_lt (W : Window A z₀ φ L D U) (h : Hoop A k v) (i : ZMod k) (h1 : |pos z₀ φ (v i)| ≤ L - 1) (h2 : -U ≤ lvl z₀ φ (v i)) :
    pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) := by
  have hlt := W.lt
  have h3 := abs_le.1 h1
  set s := (U + D) / 2 with hs
  have key : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ (pos z₀ φ (v (i + 1)) - pos z₀ φ (v i)) * (-s - lvl z₀ φ (v i)) -
      (lvl z₀ φ (v (i + 1)) - lvl z₀ φ (v i)) * x := by
    intro x hx
    have hx' := abs_le.1 hx
    have h4 : pt z₀ φ (pos z₀ φ (v i) + x) (-s) ∈ hull A := by
      apply W.sub
      rw [mem_slab, pos_pt, lvl_pt]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h5 := h.hull_left i h4
    rw [cross_pos_lvl z₀ φ, pos_pt, lvl_pt, add_sub_cancel_left] at h5
    exact h5
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  have h6 := dist_sq_pos_lvl z₀ φ (v (i + 1)) (v i)
  rw [dist_comm, h.side i, one_pow] at h6
  set a := pos z₀ φ (v (i + 1)) - pos z₀ φ (v i)
  set b := lvl z₀ φ (v (i + 1)) - lvl z₀ φ (v i)
  by_contra h7
  have ha : 0 ≤ a := by
    simp only [a]
    linarith
  have h8 : 0 < s + lvl z₀ φ (v i) := by linarith
  have h9 : 0 ≤ a * (s + lvl z₀ φ (v i)) := mul_nonneg ha h8.le
  have hb : b = 0 := by linarith
  have ha0 : a * (s + lvl z₀ φ (v i)) = 0 := by linarith
  have ha1 := (mul_eq_zero.1 ha0).resolve_right h8.ne'
  rw [ha1, hb] at h6
  norm_num at h6
theorem upper_of_pos_lt (W : Window A z₀ φ L D U) (h : Hoop A k v) (i : ZMod k) (h1 : |pos z₀ φ (v i)| ≤ L)
    (h2 : pos z₀ φ (v (i + 1)) < pos z₀ φ (v i)) : -U ≤ lvl z₀ φ (v i) := by
  by_contra h3
  rw [not_le] at h3
  have hlt := W.lt
  have h4 : pt z₀ φ (pos z₀ φ (v i)) (-U) ∈ hull A := by
    apply W.sub
    rw [mem_slab, pos_pt, lvl_pt]
    exact ⟨h1, by linarith, le_rfl⟩
  have h5 := h.hull_left i h4
  rw [cross_pos_lvl z₀ φ, pos_pt, lvl_pt, sub_self, mul_zero, sub_zero] at h5
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
end Window
theorem pos_add_e (z₀ : R2d) (φ β : ℝ) (z : R2d) : pos z₀ φ (z + e β) = pos z₀ φ z + Real.cos (β - φ) := by
  rw [pos, pos, add_sub_right_comm, inner_add_left, inner_e_e]
theorem exists_turn_of_cos_neg {x : ℝ} (hx : Real.cos x < 0) : ∃ l : ℤ, π / 2 < x + l * (2 * π) ∧ x + l * (2 * π) < 3 * π / 2 := by
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos (-(π / 2)) x
  have h2 : toIcoMod Real.two_pi_pos (-(π / 2)) x = x + (-toIcoDiv Real.two_pi_pos (-(π / 2)) x : ℤ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  have h5 := h1.2
  refine ⟨-toIcoDiv Real.two_pi_pos (-(π / 2)) x, ?_, by linarith⟩
  by_contra h3
  have h4 := Real.cos_nonneg_of_mem_Icc ⟨h1.1, not_lt.1 h3⟩
  rw [Real.cos_add_int_mul_two_pi] at h4
  linarith
end E99Hoop.Price
end

section -- E99Hoop.Price.ToLimit
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
noncomputable section
theorem pos_scale {R : ℝ} (hR : R ≠ 0) (o x z : R2d) (φ : ℝ) : pos (o + R • x) φ z = R * pos x φ (R⁻¹ • (z - o)) := by
  have h : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR]
    abel
  rw [pos, pos, h, real_inner_smul_left]
theorem lvl_scale {R : ℝ} (hR : R ≠ 0) (o x z : R2d) (φ : ℝ) : lvl (o + R • x) φ z = R * lvl x φ (R⁻¹ • (z - o)) := by
  have h : z - (o + R • x) = R • (R⁻¹ • (z - o) - x) := by
    rw [smul_sub, smul_inv_smul₀ hR]
    abel
  rw [lvl, lvl, h, real_inner_smul_left]
theorem pos_self (x : R2d) (φ : ℝ) : pos x φ x = 0 := by simp [pos]
theorem lvl_self (x : R2d) (φ : ℝ) : lvl x φ x = 0 := by simp [lvl]
theorem mem_ball_of_slab {x z : R2d} {φ l a c k s : ℝ} (hz : z ∈ slab x φ l a c) (ha : -k ≤ a) (hc : c ≤ k) (hs : l + k ≤ s) :
    z ∈ Metric.closedBall x s := by
  rw [mem_slab] at hz
  have h := dist_le_pos_lvl x φ z x
  rw [pos_self, lvl_self, sub_zero, sub_zero] at h
  have h1 : |lvl x φ z| ≤ k := abs_le.2 ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall]
  linarith
theorem scaled_subset {A : ℕ → Finset R2d} {o : ℕ → R2d} {n : ℕ} {x : R2d} {φ l a c k s : ℝ} (ha : -k ≤ a) (hc : c ≤ k)
    (hs : l + k ≤ radius (A n) * s) : slab (o n + radius (A n) • x) φ l a c ⊆ Limit.bigDisk A o n x s := fun _ hz =>
  mem_ball_of_slab hz ha hc hs
theorem exIn_le_exMeet {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (hUV : U ⊆ V) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (h3 : ∀ T ∈ 𝒯, T.card = 3) :
    exIn 𝒯 U ≤ exMeet 𝒯 V := by
  classical
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, _, centroid_mem_hull (h3 T h1), hUV h2⟩
theorem exIn_lt {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (h : Limit.LimData A o tri μ) {x : R2d} {φ s : ℝ} (hs : 0 ≤ s) {l a c : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hsub : ∀ᶠ n in atTop, slab (o n + radius (A n) • x) φ (l n) (a n) (c n) ⊆ Limit.bigDisk A o n x s) :
    ∀ᶠ n in atTop, exIn (tri n) (slab (o n + radius (A n) • x) φ (l n) (a n) (c n)) ≤ (μ.real (Metric.closedBall x s) + η) * radius (A n) := by
  filter_upwards [hsub, h.exMeet_lt (y := x) hs hη] with n h1 h2
  exact (exIn_le_exMeet h1 (h.adm n) fun T hT => ((h.del n).triple T hT).2.1).trans h2.le
theorem mass_ge {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {b C M h ρ σ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ h)
    (hfin : ∀ η > 0, ∀ᶠ n in atTop, ∃ t : ℝ, 0 ≤ t ∧ t ≤ η * R n ∧
      b * (R n * ρ) - C * (t + σ * (R n * ρ) + h ^ 2 * (R n * ρ) ^ 2 / (h * (R n * ρ)) + h * (R n * ρ) + 1) ≤ (M + η) * R n) :
    (b - 3 * |C| * h) * ρ ≤ M := by
  have hC := abs_nonneg C
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  obtain ⟨η, hη, hη2⟩ : ∃ η > 0, (1 + 2 * |C|) * η ≤ η' := ⟨η' / (1 + 2 * |C|), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨n, ⟨t, ht0, ht, h1⟩, h2, h3⟩ := ((hfin η hη).and ((hR.eventually_gt_atTop 0).and (hR.eventually_ge_atTop (1 / η)))).exists
  set r := R n
  have h4 : 1 ≤ η * r := by
    rw [div_le_iff₀ hη] at h3
    linarith
  have hrρ : 0 < r * ρ := mul_pos h2 hρ
  have h5 : h ^ 2 * (r * ρ) ^ 2 / (h * (r * ρ)) = h * (r * ρ) := by field_simp
  rw [h5] at h1
  have h6 : σ * (r * ρ) ≤ h * (r * ρ) := mul_le_mul_of_nonneg_right hσ hrρ.le
  have h7 : 0 ≤ σ * (r * ρ) := mul_nonneg hσ0 hrρ.le
  have h8 : 0 ≤ h * (r * ρ) := by positivity
  have h9 : C * (t + σ * (r * ρ) + h * (r * ρ) + h * (r * ρ) + 1) ≤ |C| * (2 * (η * r) + 3 * (h * (r * ρ))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h10 : ((b - 3 * |C| * h) * ρ) * r ≤ (M + (1 + 2 * |C|) * η) * r := by linarith
  have h11 := le_of_mul_le_mul_right h10 h2
  linarith
theorem tendsto_mul_nhdsGT {k : ℝ} (hk : 0 < k) : Tendsto (fun ρ : ℝ => k * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ => k * ρ) (𝓝 0) (𝓝 (k * 0)) := tendsto_id.const_mul k
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact mul_pos hk hρ
theorem density_ge {g : ℝ → ℝ} {D b K k : ℝ} (hk : 0 ≤ k) (hlim : Tendsto (fun r => g r / (2 * r)) (𝓝[>] 0) (𝓝 D))
    (h : ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - K * h) * ρ ≤ g ((1 / 2 + k * h) * ρ)) : b ≤ D := by
  have key : ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → b - K * h ≤ D * (1 + 2 * (k * h)) := by
    intro h' h0 h1
    have hs : 0 < 1 / 2 + k * h' := by positivity
    have h2 := hlim.comp (tendsto_mul_nhdsGT hs)
    have h3 : (b - K * h') / (1 + 2 * (k * h')) ≤ D := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [h h' h0 h1, self_mem_nhdsWithin] with ρ h4 hρ
      have hρ : 0 < ρ := hρ
      rw [Function.comp_apply, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + 2 * (k * h') by positivity)]
    rwa [div_le_iff₀ (by positivity)] at h3
  have h1 : Tendsto (fun h' : ℝ => b - K * h') (𝓝[>] 0) (𝓝 (b - K * 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h' : ℝ => D * (1 + 2 * (k * h'))) (𝓝[>] 0) (𝓝 (D * (1 + 2 * (k * 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with h' hh
    exact key h' hh.1 hh.2)
  simpa using h3
end
end E99Hoop.Price
end

section -- E99Hoop.Rim.Hull
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Rim
noncomputable section
theorem eq_of_pos_lvl {z₀ a b : R2d} {φ : ℝ} (h1 : pos z₀ φ a = pos z₀ φ b) (h2 : lvl z₀ φ a = lvl z₀ φ b) : a = b := by
  have h := Price.dist_sq_pos_lvl z₀ φ a b
  rw [h1, h2] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, pow_eq_zero_iff, dist_eq_zero] at h
  exact h
theorem pos_comb (z₀ : R2d) (φ : ℝ) (a b : R2d) (t : ℝ) : pos z₀ φ ((1 - t) • a + t • b) = (1 - t) * pos z₀ φ a + t * pos z₀ φ b := by
  simp only [Price.pos_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem lvl_comb (z₀ : R2d) (φ : ℝ) (a b : R2d) (t : ℝ) : lvl z₀ φ ((1 - t) • a + t • b) = (1 - t) * lvl z₀ φ a + t * lvl z₀ φ b := by
  simp only [Price.lvl_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem comb_mem {K : Set R2d} (hK : Convex ℝ K) {a b : R2d} (ha : a ∈ K) (hb : b ∈ K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • a + t • b ∈ K :=
  hK ha hb (by linarith) h0 (by linarith)
theorem exists_at_pos {K : Set R2d} (hK : Convex ℝ K) {z₀ a b : R2d} {φ x : ℝ} (ha : a ∈ K) (hb : b ∈ K) (h1 : pos z₀ φ a ≤ x) (h2 : x ≤ pos z₀ φ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • a + t • b ∈ K ∧ pos z₀ φ ((1 - t) • a + t • b) = x := by
  rcases h1.eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, comb_mem hK ha hb le_rfl zero_le_one, by rw [pos_comb, h]; ring⟩
  · have h3 : 0 < pos z₀ φ b - pos z₀ φ a := by linarith
    have h4 : (x - pos z₀ φ a) / (pos z₀ φ b - pos z₀ φ a) ≤ 1 := by
      rw [div_le_one h3]
      linarith
    have h5 : 0 ≤ (x - pos z₀ φ a) / (pos z₀ φ b - pos z₀ φ a) := div_nonneg (by linarith) h3.le
    refine ⟨_, h5, h4, comb_mem hK ha hb h5 h4, ?_⟩
    rw [pos_comb]
    field_simp
    ring
theorem mem_of_between {K : Set R2d} (hK : Convex ℝ K) {z₀ a b z : R2d} {φ : ℝ} (ha : a ∈ K) (hb : b ∈ K) (h1 : pos z₀ φ a = pos z₀ φ z)
    (h2 : pos z₀ φ b = pos z₀ φ z) (h3 : lvl z₀ φ a ≤ lvl z₀ φ z) (h4 : lvl z₀ φ z ≤ lvl z₀ φ b) : z ∈ K := by
  rcases (h3.trans h4).eq_or_lt with h | h
  · rwa [eq_of_pos_lvl h1 (le_antisymm h3 (by rw [h]; exact h4))] at ha
  · have h5 : 0 < lvl z₀ φ b - lvl z₀ φ a := by linarith
    have h6 : (lvl z₀ φ z - lvl z₀ φ a) / (lvl z₀ φ b - lvl z₀ φ a) ≤ 1 := by
      rw [div_le_one h5]
      linarith
    have h7 : 0 ≤ (lvl z₀ φ z - lvl z₀ φ a) / (lvl z₀ φ b - lvl z₀ φ a) := div_nonneg (by linarith) h5.le
    have h8 := comb_mem hK ha hb h7 h6
    convert h8 using 1
    refine eq_of_pos_lvl (z₀ := z₀) (φ := φ) ?_ ?_
    · rw [pos_comb, h1, h2]
      ring
    · rw [lvl_comb]
      field_simp
      ring
theorem mem_of_under {K : Set R2d} (hK : Convex ℝ K) {z₀ O p q w z : R2d} {φ t : ℝ} (hO : O ∈ K) (hp : p ∈ K) (hq : q ∈ K) (hw : w ∈ K) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hwz : pos z₀ φ w = pos z₀ φ z) (hzw : lvl z₀ φ z ≤ lvl z₀ φ w)
    (p1 : (1 - t) * pos z₀ φ p + t * pos z₀ φ O ≤ pos z₀ φ z) (p2 : (1 - t) * lvl z₀ φ p + t * lvl z₀ φ O ≤ lvl z₀ φ z)
    (q1 : pos z₀ φ z ≤ (1 - t) * pos z₀ φ q + t * pos z₀ φ O) (q2 : (1 - t) * lvl z₀ φ q + t * lvl z₀ φ O ≤ lvl z₀ φ z) : z ∈ K := by
  obtain ⟨s, s0, s1, hs, hsx⟩ := exists_at_pos (z₀ := z₀) (φ := φ) hK (comb_mem hK hp hO h0 h1) (comb_mem hK hq hO h0 h1) (x := pos z₀ φ z)
    (by rw [pos_comb]; exact p1) (by rw [pos_comb]; exact q1)
  refine mem_of_between hK hs hw hsx hwz ?_ hzw
  rw [lvl_comb, lvl_comb, lvl_comb]
  nlinarith
theorem exists_angle {x y : ℝ} (hxy : x < y) (hy : y < x + π) {u : R2d} (h1 : 0 < cross (e x) u) (h2 : 0 ≤ cross u (e y)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ψ : ℝ, x < ψ ∧ ψ ≤ y ∧ u = ρ • e ψ := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp [cross] at h1
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨β, -, hβ⟩ := exists_e_eq (v := ‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have hu2 : ∀ k : ℤ, u = ‖u‖ • e (β + k * (2 * π)) := fun k => by
    rw [e_add_int_two_pi, ← hβ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (Real.two_pi_pos) β x
  rw [zsmul_eq_mul] at k1 k2
  set ψ := β + k * (2 * π) with hψ
  have hu3 := hu2 k
  rw [hu3, cross_smul_right, cross_e_e] at h1
  rw [hu3, cross_smul_left, cross_e_e] at h2
  have s1 := pos_of_mul_pos_right h1 hn.le
  have s2 := nonneg_of_mul_nonneg_right h2 hn
  refine ⟨‖u‖, hn, ψ, k1, ?_, hu3⟩
  have h3 : ψ < x + π := by
    by_contra hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ψ - x - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  by_contra hc
  have := Real.sin_neg_of_neg_of_neg_pi_lt (x := y - ψ) (by linarith) (by linarith)
  linarith
theorem mem_sector {o z : R2d} {x y : ℝ} (hxy : x < y) (hy : y < x + π) (h1 : 0 < cross (e x) (z - o)) (h2 : 0 ≤ cross (z - o) (e y)) : z ∈ sector o x y := by
  obtain ⟨ρ, hρ, ψ, h3, h4, h5⟩ := exists_angle hxy hy h1 h2
  exact ⟨ρ, hρ, ψ, h3, h4, by rw [← h5]; abel⟩
theorem le_infDist_ray {o c z : R2d} {x r : ℝ} (hc : c - o = ‖c - o‖ • e x) (h : r ≤ |cross (e x) (z - o)|) : r ≤ Metric.infDist z (segment ℝ o c) := by
  refine (Metric.le_infDist ⟨o, left_mem_segment ℝ o c⟩).2 fun q hq => h.trans ?_
  obtain ⟨a, b, -, -, hab, rfl⟩ := hq
  have h1 : a • o + b • c - o = (b * ‖c - o‖) • e x := by
    rw [mul_smul, ← hc]
    obtain rfl : a = 1 - b := by linarith
    module
  have h2 : cross (e x) (z - o) = cross (e x) (z - (a • o + b • c)) := by
    rw [show z - o = (z - (a • o + b • c)) + (a • o + b • c - o) by abel, cross_add_right, h1, cross_smul_right, cross_self, mul_zero, add_zero]
  rw [h2, ← inner_J_left, J_e, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, one_mul]
variable {A : Finset R2d}
theorem le_depth {z : R2d} {r : ℝ} (hA : (frontier (hull A)).Nonempty) (h : Metric.ball z r ⊆ hull A) : r ≤ depth A z := by
  refine (Metric.le_infDist hA).2 fun q hq => ?_
  by_contra hc
  rw [not_le, dist_comm] at hc
  have h1 : q ∈ interior (hull A) := interior_maximal h Metric.isOpen_ball hc
  exact hq.2 h1
theorem depth_le {z w : R2d} (hz : z ∈ hull A) (hw : w ∉ hull A) : depth A z ≤ dist z w := by
  have hc : IsPreconnected (segment ℝ z w) := (convex_segment z w).isPreconnected
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ segment ℝ z w, q ∈ frontier (hull A) := by
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed (hull A) := (Set.Finite.isCompact_convexHull ℝ A.finite_toSet).isClosed
    have key : ∀ y ∈ segment ℝ z w, y ∈ hull A → y ∈ interior (hull A) := fun y hy h1 => by
      by_contra h2
      exact hcon y hy ⟨subset_closure h1, h2⟩
    obtain ⟨y, -, h1, h2⟩ := hc (interior (hull A)) (hull A)ᶜ isOpen_interior hcl.isOpen_compl
      (fun y hy => by
        by_cases h1 : y ∈ hull A
        · exact Or.inl (key y hy h1)
        · exact Or.inr h1)
      ⟨z, left_mem_segment ℝ z w, key z (left_mem_segment ℝ z w) hz⟩ ⟨w, right_mem_segment ℝ z w, hw⟩
    exact h2 (interior_subset h1)
  refine (Metric.infDist_le_dist_of_mem hqf).trans ?_
  have := dist_add_dist_of_mem_segment hq
  linarith [dist_nonneg (x := q) (y := w)]
theorem depth_nonneg (z : R2d) : 0 ≤ depth A z := Metric.infDist_nonneg
theorem depth_lip (z w : R2d) : depth A z ≤ depth A w + dist z w := Metric.infDist_le_infDist_add_dist
theorem exIn_mono' {𝒯 : Finset (Finset R2d)} {Y : Finset R2d} (hd : IsDelaunay Y 𝒯) (ha : ∀ T ∈ 𝒯, AdmissibleF T) {U V : Set R2d}
    (h : ∀ z ∈ hull Y, z ∈ U → z ∈ V) : exIn 𝒯 U ≤ exIn 𝒯 V := by
  classical
  unfold exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => (ha T (Finset.mem_filter.1 hT).1).exF_nonneg)
  rw [Finset.mem_filter] at hT ⊢
  have h1 := hd.triple T hT.1
  exact ⟨hT.1, h _ (convexHull_mono (Finset.coe_subset.2 h1.1) (Price.centroid_mem_hull h1.2.1)) hT.2⟩
theorem exIn_nonneg' {𝒯 : Finset (Finset R2d)} (ha : ∀ T ∈ 𝒯, AdmissibleF T) (U : Set R2d) : 0 ≤ exIn 𝒯 U := by
  classical
  exact Finset.sum_nonneg fun T hT => (ha T (Finset.mem_filter.1 hT).1).exF_nonneg
namespace RimData
variable (H : RimData A)
theorem D_ge : 400 ≤ H.D := H.big
theorem c_mem (i : ℤ) : H.c i ∈ A := H.hoop.mem _
theorem c_mem_hull (i : ℤ) : H.c i ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 (H.c_mem i))
theorem o_mem_hull : H.o ∈ hull A := Exchange.RimBlock.centre_mem H.round H.big
theorem c_step (i : ℤ) : H.c (i + 1) - H.c i = e (H.α i) := H.angles.dir i
theorem c_polar (i : ℤ) : H.c i - H.o = ‖H.c i - H.o‖ • e (H.φ i) := H.polar.polar i
theorem c_frontier (i : ℤ) : H.c i ∈ frontier (hull A) := H.hoop.segment_subset_frontier _ (left_mem_segment ℝ _ _)
include H in
theorem frontier_nonempty : (frontier (hull A)).Nonempty := ⟨_, H.c_frontier 0⟩
theorem radius_bounds (i : ℤ) : H.D / 2 - 11 / 10 * √H.D ≤ ‖H.c i - H.o‖ ∧ ‖H.c i - H.o‖ ≤ H.D / 2 + 11 / 10 * √H.D := by
  rw [← dist_eq_norm]
  exact ⟨H.round.le_dist_frontier (H.c_frontier i), H.round.outer _ (H.c_mem_hull i)⟩
theorem side_normal (i : ℤ) {x y : R2d} (hx : x ∈ segment ℝ (H.c i) (H.c (i + 1))) (hy : y ∈ hull A) : inner ℝ (y - x) (e (H.α i - π / 2)) ≤ 0 :=
  H.hoop.normal_side_int H.angles i hx y hy
theorem α_mono : StrictMono H.α := H.angles.strictMono
theorem φ_mono : StrictMono H.φ := H.polar.strictMono H.big
theorem φ_sub_le (i : ℤ) (n : ℕ) : |H.φ (i + n) - H.φ i - 2 * n / H.D| ≤ 2 * n / H.D * (9 / √H.D) := by
  have hD : 0 < H.D := by linarith [H.D_ge]
  have h := H.polar.abs_sum_sub_le i n
  change |H.D / 2 * _ - _| ≤ _ * (9 / √H.D) at h
  have h1 : H.φ (i + n) - H.φ i - 2 * n / H.D = 2 / H.D * (H.D / 2 * (H.φ (i + n) - H.φ i) - n) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 / H.D * (n * (9 / √H.D)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring
theorem next_le (i : ℤ) : H.α (i + 1) - H.α i ≤ 2 * (33 / 10 / √√H.D) := by
  have h1 := abs_le.1 (H.polar.near (i + 1))
  have h2 := abs_le.1 (H.polar.near_next i)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h1 h2
  linarith [h1.1, h2.2]
theorem turn_le (i : ℤ) (n : ℕ) : H.α (i + n) - H.α i ≤ 2 * n / H.D * (1 + 9 / √H.D) + 2 * (33 / 10 / √√H.D) := by
  have h1 := abs_le.1 (H.polar.near (i + n))
  have h2 := abs_le.1 (H.polar.near i)
  change -(33 / 10 / √√H.D) ≤ _ ∧ _ ≤ 33 / 10 / √√H.D at h1 h2
  have h3 := (abs_le.1 (H.φ_sub_le i n)).2
  linarith [h1.1, h2.2]
end RimData
end
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.Statement
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
variable {A : Finset R2d}
def win (z₀ : R2d) (φ t₁ t₂ y₁ y₂ : ℝ) : Set R2d := {z | (t₁ ≤ pos z₀ φ z ∧ pos z₀ φ z ≤ t₂) ∧ y₁ ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ y₂}
structure Right (H : RimData A) (ι σ ϑ η θr : ℝ) (a : ℤ) (N : ℕ) : Prop where
  clean : H.Clean ι ϑ a N
  lat : ∃ (θ : ℝ) (p : R2d), H.FitsStrip ι σ a N θ p ∧ tiltDist θ θr ≤ 4 * η / N
def share (V : Finset ℤ) (a : ℤ) (N : ℕ) : ℝ := ((V.filter fun j => a ≤ j ∧ j < a + N).card : ℝ)
def NotBad (H : RimData A) (ι g : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ) : Prop := g * N - share V a N < H.cost ι a N
def Unique (ι σ η N₀ : ℝ) : Prop :=
  ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
    ∀ (θ θ' : ℝ) (p p' : R2d), H.FitsStrip ι σ a N θ p → H.FitsStrip ι σ a N θ' p' → tiltDist θ θ' ≤ η / (2 * N)
def LongStep (b : ℝ) : Prop :=
  ∃ ι₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ ι₀ → ∀ η σ ϑ N₀ : ℝ, 0 < η → η < 1 / 100 → 0 < σ → σ ≤ ι₀ → 0 < ϑ → ϑ ≤ ι * b / 8 → Unique ι σ η N₀ →
    ∃ Λ : ℝ, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), 0 ≤ g → g ≤ √3 * b → D₀ ≤ H.D →
      Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Right H ι σ ϑ η θr a N →
      (∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → N' < N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N') → NotBad H ι g V a N
def FirstRun : Prop :=
  ∃ σ₀ > 0, ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i →
    ∀ ι σ ϑ N₀ : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < σ → σ ≤ σ₀ → 0 < ϑ →
      (∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 → H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : R2d), H.FitsStrip ι σ a N θ p) →
      ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ᶠ n in Filter.atTop, ∃ (H : RimData (A n)) (a : ℤ) (N : ℕ) (θr : ℝ) (p : R2d),
        ρ / 2 * H.D ≤ N ∧ (N : ℝ) ≤ ρ * H.D ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θr p ∧ H.cost ι a N ≤ (L.a α * (1 + 10 * ι) + ε) * N ∧
        ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ
def ExcFew : Prop :=
  ∀ᵐ τ₀ : ℝ, GoodTilt τ₀ ∧ NoCoincidence τ₀ ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
    ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) →
      ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
        ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w τ₀ - ε ≤ w τ
def SharpFew : Prop :=
  ∀ ε > 0, ∃ K : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 100 → ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
    ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N →
      H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V
structure Flat (H : RimData A) (κ : ℝ) (a : ℤ) (N : ℕ) : Prop where
  deep : ∀ (u v : ℕ) (z : R2d), u + v ≤ N → u + κ * N ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ u + v - κ * N →
    κ * N ≤ lvl (H.c a) (H.α a) z → lvl (H.c a) (H.α a) z ≤ N / 5 →
    z ∈ H.band (a + u) v (lvl (H.c a) (H.α a) z - κ * N) (lvl (H.c a) (H.α a) z + κ * N) ∧ z ∈ H.ends (a + u) v
  shallow : ∀ (u v : ℕ) (z : R2d) (y : ℝ), u + v ≤ N → u + κ * N ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ u + v - κ * N →
    z ∈ hull A → lvl (H.c a) (H.α a) z ≤ y → 0 ≤ y → y ≤ N / 5 → z ∈ H.band (a + u) v 0 (y + κ * N)
  above : ∀ z ∈ hull A, 0 ≤ pos (H.c a) (H.α a) z → pos (H.c a) (H.α a) z ≤ N → -(κ * N) ≤ lvl (H.c a) (H.α a) z
  corner : ∀ j : ℕ, j ≤ N → |pos (H.c a) (H.α a) (H.c (a + j)) - j| ≤ κ * N ∧ |lvl (H.c a) (H.α a) (H.c (a + j))| ≤ κ * N
  side : ∀ j : ℕ, j ≤ N → 0 ≤ H.α (a + j) - H.α a ∧ H.α (a + j) - H.α a ≤ κ
def FlatWindow : Prop :=
  ∀ κ > 0, κ ≤ 1 / 100 → ∃ ρ₀ > 0, ∃ N₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ ρ₀ * H.D → Flat H κ a N
def RimPay (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 200 → ∀ κ > 0, ∃ ϑ > 0, ∃ Λ : ℝ, ∃ ρ₀ > 0, ∃ D₀ : ℝ, ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), D₀ ≤ H.D →
    Λ * √H.D ≤ N → (N : ℝ) ≤ ρ₀ * H.D → exIn H.tri (H.band a N (ι * N / 64) (ι * N)) ≤ ϑ * N →
    (b - C * ι - κ) * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2))
def StripPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ), 0 < κ → κ < 1 / 4 → 0 < p₁ → p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ S θ : ℝ) (o : R2d) (W : Finset ℕ) (θW : ℕ → ℝ) (oW : ℕ → R2d), S₀ ≤ S → Sep (Y : Set R2d) →
      IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) → win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y →
      Fits (unitLattice θ o) Y (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2) →
      exIn 𝒯 (win z₀ φ (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S →
      (∀ k ∈ W, k < K ∧ Fits (unitLattice (θW k) (oW k)) Y (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2) ∧
        exIn 𝒯 (win z₀ φ ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S ∧ M ≤ S * tiltDist (θW k) θ) →
      (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (win z₀ φ 0 (K * S) (p₁ * S) (q₂ * S))
end
end ShortRun
end E99Hoop
end

section -- E99Hoop.Block.Defs
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
structure Runs where
  A : ℕ → Finset R2d
  H : ∀ n, Rim.RimData (A n)
  a : ℕ → ℤ
  N : ℕ → ℕ
  i : ℕ → ℤ
  φ : ℝ
  lam : ℝ
  K : ℝ
  lam_pos : 0 < lam
  top : Tendsto (fun n => (H n).D) atTop atTop
  len : Tendsto (fun n => (N n : ℝ) / √(H n).D) atTop (𝓝 lam)
  turn : ∀ n, (H n).turn (a n) (N n) ≤ K * N n / (H n).D
  lo : ∀ n, a n ≤ i n
  hi : ∀ n, i n < a n + N n
  dir : Tendsto (fun n => e ((H n).α (i n) + π)) atTop (𝓝 (e φ))
namespace Runs
variable (S : Runs)
def R (n : ℕ) : ℝ := √(S.H n).D
def o (n : ℕ) : R2d := (S.H n).c (S.a n + S.N n)
def β (n : ℕ) : ℝ := (S.H n).α (S.i n)
def tri (n : ℕ) : Finset (Finset R2d) := (S.H n).tri
def ν : R2d := e (S.φ + π / 2)
def G' (ι : ℝ) : Set R2d := {z | 0 < pos 0 S.φ z ∧ pos 0 S.φ z < S.lam ∧ -(3 * ι * S.lam) < lvl 0 S.φ z ∧ lvl 0 S.φ z < 1}
def G (ι : ℝ) : Set R2d := Dens.halfPlane 0 S.ν ∩ S.G' ι
def σ (ι : ℝ) : Measure R2d := Dens.lineMeasure 0 (e S.φ) (S.G' ι)
def strip (ι : ℝ) : Set R2d := {z | 0 < pos 0 S.φ z ∧ pos 0 S.φ z < S.lam ∧ -(2 * ι * S.lam) < lvl 0 S.φ z ∧ lvl 0 S.φ z < -(ι * S.lam)}
def Along (d : ℕ → ℝ) : Prop := Limit.Near S.R d S.β
def comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Runs where
  A := S.A ∘ ψ
  H := fun n => S.H (ψ n)
  a := S.a ∘ ψ
  N := S.N ∘ ψ
  i := S.i ∘ ψ
  φ := S.φ
  lam := S.lam
  K := S.K
  lam_pos := S.lam_pos
  top := S.top.comp hψ.tendsto_atTop
  len := S.len.comp hψ.tendsto_atTop
  turn := fun n => S.turn (ψ n)
  lo := fun n => S.lo (ψ n)
  hi := fun n => S.hi (ψ n)
  dir := S.dir.comp hψ.tendsto_atTop
end Runs
structure BlkAux (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) (G : Set R2d) where
  μ : Measure R2d
  fin : IsFiniteMeasure μ
  weak : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ S.G' ι →
    Tendsto (fun n => (S.R n)⁻¹ * ∑ T ∈ S.tri n, exF T * f ((S.R n)⁻¹ • (centroid T - S.o n))) atTop (𝓝 (∫ x, f x ∂μ))
  mass : ∀ c : ℝ, (∀ᶠ n in atTop, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) → μ.real Set.univ ≤ c
  lim : Box.Lim G S.R S.A S.o S.tri (μ.restrict G)
  K : Box.Classes G S.R S.A S.o (μ.restrict G)
  p : K.ι
  near : Limit.Near S.R (K.dir p) θ
  along : ∀ j, S.Along (K.dir j) ∨ Tendsto (fun n => S.R n * tiltDist (K.dir j n) (S.β n)) atTop atTop
abbrev Blk (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) := BlkAux S ι θ (S.G ι)
instance {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} {G : Set R2d} (B : BlkAux S ι θ G) : IsFiniteMeasure B.μ := B.fin
def BlockExists : Prop :=
  ∃ σ₁ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Runs) (ι η c : ℝ) (θ : ℕ → ℝ) (p : ℕ → R2d), 0 < ι → ι ≤ 1 / 100 → 0 < η → η ≤ 1 → ι * η ≤ σ₁ →
    (∀ n, (S.H n).FitsStrip ι (ι * η) (S.a n) (S.N n) (θ n) (p n)) → (∀ n, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) →
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (B : Blk (S.comp hψ) ι (θ ∘ ψ)), volume.real (S.strip ι \ B.K.E B.p) ≤ C * η * ι * S.lam ^ 2
structure RimPoint (S : Runs) (ι : ℝ) (m : Measure R2d) (E : Set R2d) (x : R2d) : Prop where
  mem : x ∈ S.G' ι
  rim : lvl 0 S.φ x = 0
  thin : Tendsto (fun r : ℝ => (m.restrict (S.G ι)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0)
  fills : Tendsto (fun r : ℝ => volume.real ((S.G ι ∩ Metric.ball x r) \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)
def RimOther (b : ℝ) : Prop :=
  ∀ (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) (B : Blk S ι θ) (j : B.K.ι) (x : R2d) (D : ℝ), 0 < ι → ¬ S.Along (B.K.dir j) → RimPoint S ι B.μ (B.K.E j) x →
    Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → b ≤ D
def RimOwn : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
    ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (x : R2d) (D W B₀ : ℝ), 0 < ι → RimPoint S ι B.μ (B.K.E B.p) x →
      Tendsto (fun r : ℝ => B.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) →
      (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, GoodTilt (τ n)) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) → (∀ᶠ n in atTop, W ≤ w (τ n)) →
      W - C * √η ≤ D
def PairSupply : Prop :=
  ∀ (S : Runs) (ι : ℝ) (θ : ℕ → ℝ) (B : Blk S ι θ) (Z : Zigzag.Para) (j : B.K.ι) (x c : R2d) (γ : ℝ), 0 < ι → S.Along (B.K.dir j) → x ∈ S.G ι → B.p ≠ j → c ≠ 0 →
    ‖c‖⁻¹ • c = e (γ + π / 2) → Dens.FlatAt (B.μ.restrict (S.G ι)) x c → Dens.FillsHalf (B.K.E B.p) x (-c) → Dens.FillsHalf (B.K.E j) x c →
    0 < Z.η → 0 < Z.h → Z.h ≤ 1 / 8 → 0 ≤ Z.B → (Z.𝒰 : Filter ℕ) ≤ atTop → (∀ n, Z.H n = S.R n) → (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) →
    Z.Supplied (e (γ - S.φ + π / 2)) ((1 + 8 * Z.h) / ‖c‖)
def VectorExists : Prop :=
  ∀ (F : R2d → ℝ) (a C m : ℝ), 0 < a → (∀ ν : R2d, ‖ν‖ = 1 → a ≤ F ν ∧ F ν ≤ C) → (∀ ν, F (rot (π / 3) ν) = F ν) → 0 ≤ m →
    (∀ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → R2d), (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) → m ≤ ∑ i, lam i * F (ν i)) →
    ∃ v : R2d, (inner ℝ v (e (π / 2)) : ℝ) = m ∧ ‖v‖ ≤ 2 / √3 * m ∧ ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν
def Calibration : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Runs) (ι η m₀ q err : ℝ) (μ : Measure R2d) [IsFiniteMeasure μ] {J : Type} [Countable J] (E : J → Set R2d) (p : J) (co : J → ℝ) (v : R2d),
    0 < ι → ι ≤ 1 / 100 → 0 < η → 0 ≤ m₀ → 1 ≤ q → 0 ≤ err → Dens.IsPartition (S.G ι) E → (∃ C' : ℝ, 0 ≤ C' ∧ Dens.Iso (S.G ι) (μ.restrict (S.G ι)) E C') →
    volume.real (S.strip ι \ E p) ≤ η * ι * S.lam ^ 2 → (∀ i, 0 ≤ co i ∧ co i ≤ 1) → co p = 1 → ‖v‖ ≤ 1 → (inner ℝ v S.ν : ℝ) = m₀ →
    (∀ᵐ x ∂(μ.restrict (S.G ι)), ∀ (i j : J) (c : R2d), x ∈ S.G ι → i ≠ j → c ≠ 0 → Dens.FlatAt (μ.restrict (S.G ι)) x c → Dens.FillsHalf (E i) x (-c) →
      Dens.FillsHalf (E j) x c → (co i - co j) * (inner ℝ v c : ℝ) ≤ q) →
    (∀ (x : R2d) (i : J) (D : ℝ), RimPoint S ι μ (E i) x → Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → co i * m₀ ≤ D + err) →
    m₀ * S.lam ≤ q * μ.real Set.univ + (err + C * (ι + η)) * S.lam
end
end E99Hoop.Block
end

section -- E99Hoop.Rim.Pieces
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
noncomputable section
namespace Pc
def copies (V : Finset R2d) (s : ℕ → ℝ) : Set R2d := {q | ∃ j : ℕ, ∃ p ∈ V, q = p + !₂[s j, 0]}
def kept (τ : ℝ) (V : Finset R2d) (s : ℕ → ℝ) : Set R2d := {x | x ∈ unitLattice τ 0 ∧ x 1 ≤ 0 ∧ ∀ q ∈ copies V s, 1 ≤ dist x q}
def wall (τ : ℝ) (V : Finset R2d) (s : ℕ → ℝ) : Set R2d := copies V s ∪ kept τ V s
structure Laid (V : Finset R2d) (N T S : ℝ) (s : ℕ → ℝ) : Prop where
  sep : Sep (V : Set R2d)
  hN : 1 ≤ N
  hT : 0 ≤ T
  hS : 0 ≤ S
  box : ∀ p ∈ V, (0 ≤ p 0 ∧ p 0 ≤ N) ∧ -T ≤ p 1 ∧ p 1 ≤ 0
  lo : ∀ j : ℕ, j * (N + S + 8) + 4 ≤ s j
  hi : ∀ j : ℕ, s j ≤ j * (N + S + 8) + 4 + S
theorem add_zero_coord (p : R2d) (t : ℝ) : (p + !₂[t, 0]) 0 = p 0 + t := by simp
theorem add_one_coord (p : R2d) (t : ℝ) : (p + !₂[t, 0]) 1 = p 1 := by simp
variable {V : Finset R2d} {N T S : ℝ} {s : ℕ → ℝ} {τ : ℝ}
theorem coord_dist (p q : R2d) : |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  have h := LatK.abs_coord_le (p - q)
  rw [PiLp.sub_apply, PiLp.sub_apply, ← dist_eq_norm] at h
  exact h
theorem Laid.apart (h : Laid V N T S s) {i j : ℕ} (hij : i < j) {p q : R2d} (hp : p ∈ V) (hq : q ∈ V) : 1 ≤ dist (p + !₂[s i, 0]) (q + !₂[s j, 0]) := by
  have h1 := (coord_dist (p + !₂[s i, 0]) (q + !₂[s j, 0])).1
  rw [add_zero_coord, add_zero_coord] at h1
  have h2 := (abs_le.1 h1).1
  have h3 := (h.box p hp).1.2
  have h4 := (h.box q hq).1.1
  have h5 := h.hi i
  have h6 := h.lo j
  have h7 : ((i : ℝ) + 1) * (N + S + 8) ≤ j * (N + S + 8) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by linarith [h.hN, h.hS])
  linarith
theorem Laid.sep_copies (h : Laid V N T S s) : Sep (copies V s) := by
  rintro _ ⟨i, p, hp, rfl⟩ _ ⟨j, q, hq, rfl⟩ hne
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.apart hij hp hq
  · rw [dist_add_right]
    exact h.sep p hp q hq fun h1 => hne (by rw [h1])
  · rw [dist_comm]
    exact h.apart hij hq hp
theorem Laid.copies_one (h : Laid V N T S s) {q : R2d} (hq : q ∈ copies V s) : -T ≤ q 1 ∧ q 1 ≤ 0 := by
  obtain ⟨j, p, hp, rfl⟩ := hq
  rw [add_one_coord]
  exact (h.box p hp).2
theorem Laid.isWall (h : Laid V N T S s) (τ : ℝ) : IsWallBelow (unitLattice τ 0) (wall τ V s) (T + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | hp) q (hq | hq) hne
    · exact h.sep_copies p hp q hq hne
    · rw [dist_comm]
      exact hq.2.2 p hp
    · exact hp.2.2 q hq
    · exact sep_unitLattice τ 0 p hp.1 q hq.1 hne
  · rintro p (hp | hp)
    · exact (h.copies_one hp).2
    · exact hp.2.1
  · intro p hp
    constructor
    · rintro (hq | hq)
      · linarith [(h.copies_one hq).1]
      · exact hq.1
    · refine fun hq => Or.inr ⟨hq, by linarith [h.hT], fun q hq2 => ?_⟩
      have h1 := (abs_le.1 (coord_dist p q).2).1
      linarith [(h.copies_one hq2).1]
theorem mean_any_le {P : Set R2d} (h : Exchange.Tile τ P) {T K : ℝ} (hK : 0 < K) (x : R2d) :
    ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + √3 / 2 * (1 / K) := by
  rw [Exchange.Tile.integral_cellAt x fun y => ramp T K (-y)]
  have h1 : ∫ w in P, ramp T K (-(x 1 + w 1)) ≤ ∫ _w in P, (ramp T K (-x 1) + 1 / K) := by
    refine setIntegral_mono_on (h.integrableOn_ramp T K _) (h.integrableOn_const' _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).1]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  linarith
def near (k : ℝ) (x : R2d) : ℝ := if |-x 1 - k| ≤ 2 then 1 else 0
theorem near_nonneg (k : ℝ) (x : R2d) : 0 ≤ near k x := by
  unfold near
  split_ifs <;> norm_num
theorem mean_le {P : Set R2d} (h : Exchange.Tile τ P) {T K : ℝ} (hK : 0 < K) (x : R2d) :
    ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + (near T x + near (T + K) x) * (1 / K) := by
  have p0 : 0 ≤ 1 / K := by positivity
  have n1 := near_nonneg T x
  have n2 := near_nonneg (T + K) x
  have any : ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + 1 / K :=
    (mean_any_le h hK x).trans (by linarith [mul_le_of_le_one_left p0 Exchange.half_sqrt3_le])
  by_cases c1 : |-x 1 - T| ≤ 2
  · have c3 : near T x = 1 := if_pos c1
    rw [c3]
    linarith [mul_nonneg n2 p0]
  · by_cases c2 : |-x 1 - (T + K)| ≤ 2
    · have c3 : near (T + K) x = 1 := if_pos c2
      rw [c3]
      linarith [mul_nonneg n1 p0]
    · rw [← h.mean_affine hK (not_le.1 c1) (not_le.1 c2)]
      linarith [mul_nonneg (add_nonneg n1 n2) p0]
def reg (L D : ℝ) : Set R2d := {z | z 0 ∈ Set.Ico 0 L ∧ z 1 ∈ Set.Icc (-D) 0}
theorem measurableSet_reg (L D : ℝ) : MeasurableSet (reg L D) := by
  have c0 : Measurable fun z : R2d => z 0 := by fun_prop
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  exact (c0 measurableSet_Ico).inter (c1 measurableSet_Icc)
theorem volume_rect_ne_top (x₀ x₁ y₀ y₁ : ℝ) : volume (rect x₀ x₁ y₀ y₁) ≠ ⊤ := by
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
theorem volume_real_rect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) : volume.real (rect x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  rw [measureReal_def, volume_rect, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
theorem reg_subset (L D : ℝ) : reg L D ⊆ rect 0 L (-D) 0 := fun _ hz => ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
def free (τ : ℝ) (P : Set R2d) (V : Finset R2d) (s : ℕ → ℝ) (L D : ℝ) : Set R2d := {z ∈ reg L D | ∀ x ∈ kept τ V s, z ∉ Exchange.cellAt P x}
theorem pieceBad_subset (τ : ℝ) (o : R2d) (P : Set R2d) (V : Finset R2d) (N T t : ℝ) : pieceBad τ o P V N T t ⊆ rect (t - 3) (t + N + 3) (-(T + 3)) 0 :=
  fun _ hz => ⟨hz.1, hz.2.1⟩
theorem Laid.free_subset (h : Laid V N T S s) {P : Set R2d} (hP : Exchange.Tile τ P) (M : ℕ) (D : ℝ) :
    free τ P V s (M * (N + S + 8)) D ⊆ ⋃ j ∈ Finset.range M, (pieceBad τ 0 P V N T (s j) ∪
      (rect (j * (N + S + 8)) (s j - 3) (-1) 0 ∪ rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)) := by
  rintro z ⟨⟨⟨z0, z0'⟩, -, z1⟩, hz⟩
  have hP0 : 0 < N + S + 8 := by linarith [h.hN, h.hS]
  obtain ⟨x, hx, hzx⟩ := hP.cover 0 z
  obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
  rw [abs_le] at d0 d1
  rw [Set.mem_iUnion₂]
  by_cases hq : ∃ q ∈ copies V s, dist x q < 1
  ·
    obtain ⟨_, ⟨j, p, hp, rfl⟩, hd⟩ := hq
    obtain ⟨c0, c1⟩ := coord_dist x (p + !₂[s j, 0])
    rw [add_zero_coord] at c0
    rw [add_one_coord] at c1
    have c0 := abs_le.1 (c0.trans hd.le)
    have c1 := abs_le.1 (c1.trans hd.le)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.box p hp
    have hj : j < M := by
      have h1 : (j : ℝ) * (N + S + 8) < M * (N + S + 8) := by linarith [h.lo j]
      exact_mod_cast lt_of_mul_lt_mul_right h1 hP0.le
    exact ⟨j, Finset.mem_range.2 hj, Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, z1⟩, x, hx, hzx, Or.inr ⟨p, hp, hd⟩⟩⟩
  ·
    push Not at hq
    have x1 : 0 < x 1 := by
      by_contra hc
      exact hz x ⟨hx, not_lt.1 hc, hq⟩ hzx
    set j := ⌊z 0 / (N + S + 8)⌋₊ with hj
    have j1 : j * (N + S + 8) ≤ z 0 := by
      have := Nat.floor_le (div_nonneg z0 hP0.le)
      rwa [le_div_iff₀ hP0] at this
    have j2 : z 0 < (j + 1) * (N + S + 8) := by
      have := Nat.lt_floor_add_one (z 0 / (N + S + 8))
      rwa [div_lt_iff₀ hP0] at this
    have hjM : j < M := by
      have h1 : (j : ℝ) * (N + S + 8) < M * (N + S + 8) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right h1 hP0.le
    refine ⟨j, Finset.mem_range.2 hjM, ?_⟩
    have hT := h.hT
    rcases lt_or_ge (z 0) (s j - 3) with a1 | a1
    · exact Or.inr (Or.inl ⟨⟨j1, a1.le⟩, by linarith, z1⟩)
    · rcases lt_or_ge (s j + N + 3) (z 0) with a2 | a2
      · exact Or.inr (Or.inr ⟨⟨a2.le, j2.le⟩, by linarith, z1⟩)
      · exact Or.inl ⟨⟨a1, a2⟩, ⟨by linarith, z1⟩, x, hx, hzx, Or.inl x1⟩
theorem Laid.W_le (h : Laid V N T S s) {P : Set R2d} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) (M : ℕ) (D : ℝ) :
    volume.real (free τ P V s (M * (N + S + 8)) D) ≤ M * (β + S + 2) := by
  have fin : ∀ j : ℕ, volume (pieceBad τ 0 P V N T (s j) ∪
      (rect (j * (N + S + 8)) (s j - 3) (-1) 0 ∪ rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)) ≠ ⊤ := fun j =>
    measure_union_ne_top (ne_top_of_le_ne_top (volume_rect_ne_top _ _ _ _) (measure_mono (pieceBad_subset _ _ _ _ _ _ _)))
      (measure_union_ne_top (volume_rect_ne_top _ _ _ _) (volume_rect_ne_top _ _ _ _))
  refine (measureReal_mono (h.free_subset hP M D) ?_).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun j _ => (fin j).lt_top).ne
  · refine (Finset.sum_le_card_nsmul _ _ (β + S + 2) fun j _ => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
    refine (measureReal_union_le _ _).trans ?_
    have h1 := measureReal_union_le (μ := volume) (rect (j * (N + S + 8)) (s j - 3) (-1) 0) (rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)
    rw [volume_real_rect (by linarith [h.lo j]) (by norm_num), volume_real_rect (by linarith [h.hi j]) (by norm_num)] at h1
    linarith [hβ j]
theorem ramp_le_sum {P : Set R2d} (hP : Exchange.Tile τ P) {T K L : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hL : 0 ≤ L) (G : Finset R2d)
    (hG : ∀ x ∈ kept τ V s, -1 ≤ x 0 → x 0 ≤ L + 1 → -(T + K + 1) ≤ x 1 → x ∈ G) :
    L * (T + K / 2) ≤ ∑ x ∈ G, (∫ z in Exchange.cellAt P x, ramp T K (-z 1)) + volume.real (free τ P V s L (T + K)) := by
  set W : Set R2d := reg L (T + K) \ ⋃ x ∈ G, Exchange.cellAt P x with hW
  have hWm : MeasurableSet W := (measurableSet_reg _ _).diff (Finset.measurableSet_biUnion G fun x _ => hP.measurableSet_cellAt x)
  have hreg : volume (reg L (T + K)) ≠ ⊤ := ne_top_of_le_ne_top (volume_rect_ne_top _ _ _ _) (measure_mono (reg_subset _ _))
  have hWfin : volume W ≠ ⊤ := ne_top_of_le_ne_top hreg (measure_mono Set.sdiff_subset)
  have hWle : volume.real W ≤ volume.real (free τ P V s L (T + K)) := by
    refine measureReal_mono ?_ (ne_top_of_le_ne_top hreg (measure_mono fun z hz => hz.1))
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun x hx hzx => hz2 (Set.mem_iUnion₂.2 ⟨x, hG x hx ?_ ?_ ?_, hzx⟩)⟩
    all_goals
      obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
      rw [abs_le] at d0 d1
      obtain ⟨⟨z0, z0'⟩, z1, z1'⟩ := hz
      linarith
  set F : R2d → ℝ := fun z => ramp T K (-z 1) with hF
  have hFc : Continuous F := (continuous_ramp T K).comp (by fun_prop)
  have hF0 : ∀ z, 0 ≤ F z := fun z => ramp_nonneg _ _ _
  have hcell : ∀ x, IntegrableOn F (Exchange.cellAt P x) := fun x => by
    refine Measure.integrableOn_of_bounded (M := 1) (by rw [hP.volume_cellAt]; exact ENNReal.ofReal_ne_top) hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]
    exact ramp_le_one _ _ _
  have hCi : ∀ x, Integrable ((Exchange.cellAt P x).indicator F) := fun x => (integrable_indicator_iff (hP.measurableSet_cellAt x)).2 (hcell x)
  have hWi : Integrable (W.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hWm).2 (integrableOn_const hWfin)
  have key : ∀ z : R2d, (Set.Ico 0 (0 + L)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(T + K)) 0).indicator (fun y => ramp T K (-y)) (z 1) ≤
      ∑ x ∈ G, (Exchange.cellAt P x).indicator F z + W.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    have s0 : 0 ≤ ∑ x ∈ G, (Exchange.cellAt P x).indicator F z := Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun w _ => hF0 w) z
    have w0 : 0 ≤ W.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
    by_cases h0 : z 0 ∈ Set.Ico 0 (0 + L)
    · by_cases h1 : z 1 ∈ Set.Icc (-(T + K)) 0
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, one_mul]
        by_cases hz : z ∈ ⋃ x ∈ G, Exchange.cellAt P x
        · obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
          have h2 := Finset.single_le_sum (f := fun x => (Exchange.cellAt P x).indicator F z) (fun x _ => Set.indicator_nonneg (fun w _ => hF0 w) z) hx
          simp only [Set.indicator_of_mem hzx] at h2
          exact h2.trans (le_add_of_nonneg_right w0)
        · rw [zero_add] at h0
          rw [Set.indicator_of_mem (show z ∈ W from ⟨⟨h0, h1⟩, hz⟩)]
          linarith [ramp_le_one T K (-z 1)]
      · rw [Set.indicator_of_notMem h1, mul_zero]
        exact add_nonneg s0 w0
    · rw [Set.indicator_of_notMem h0, zero_mul]
      exact add_nonneg s0 w0
  have h1 := integral_mono_of_nonneg (μ := volume) (Filter.Eventually.of_forall fun z : R2d =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _))
    ((integrable_finsetSum G fun x _ => hCi x).add hWi) (Filter.Eventually.of_forall key)
  rw [Exchange.integral_under_ramp hT hK le_rfl 0 hL] at h1
  have e1 : ∫ z, ((fun z => ∑ x ∈ G, (Exchange.cellAt P x).indicator F z) + W.indicator fun _ => (1 : ℝ)) z =
      ∑ x ∈ G, (∫ z in Exchange.cellAt P x, F z) + volume.real W := by
    refine (integral_add (integrable_finsetSum G fun x _ => hCi x) hWi).trans ?_
    rw [integral_finsetSum _ fun x _ => hCi x, integral_indicator hWm, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_indicator (hP.measurableSet_cellAt x)
  have h2 := h1.trans e1.le
  linarith
def laidPts (V : Finset R2d) (s : ℕ → ℝ) (M : ℕ) : Finset R2d := by
  classical exact (Finset.range M).biUnion fun j => V.image fun p => p + !₂[s j, 0]
theorem mem_laidPts {M : ℕ} {q : R2d} : q ∈ laidPts V s M ↔ ∃ j < M, ∃ p ∈ V, q = p + !₂[s j, 0] := by
  classical
  simp only [laidPts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, eq_comm]
theorem Laid.card_laidPts (h : Laid V N T S s) (M : ℕ) : (laidPts V s M).card = M * V.card := by
  classical
  rw [laidPts, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective V (add_left_injective _), Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro q hq hq2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨p', hp', h1⟩ := Finset.mem_image.1 hq2
    rcases lt_or_gt_of_ne hij with h2 | h2
    · have h3 := h.apart h2 hp hp'
      rw [h1, dist_self] at h3
      linarith
    · have h3 := h.apart h2 hp' hp
      rw [h1, dist_self] at h3
      linarith
theorem Laid.cost_le (h : Laid V N T S s) {P : Set R2d} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) {K : ℝ}
    (hK : 1 ≤ K) (M : ℕ) :
    stretchCost (wall τ V s) (T + 2) K 0 (M * (N + S + 8)) ≤
      M * ((N + S + 8) * (√3 / 4) + (β + S + 2 - √3 / 2 * V.card)) + 14 * (M * (N + S + 8) / K) + (42 + 6 * (T + K + 4)) := by
  classical
  have k0 : 0 < K := by linarith
  have hT := h.hT
  set L := M * (N + S + 8) with hLdef
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (by linarith [h.hN, h.hS])
  have hw := h.isWall τ
  have hks : Sep (kept τ V s) := (sep_unitLattice τ 0).mono fun x hx => hx.1
  have hGf := rect_finite hks (-1) (L + 1) (-(T + 2 + K + 1)) 0
  set G := hGf.toFinset with hGdef
  have mG : ∀ x, x ∈ G ↔ x ∈ kept τ V s ∧ (-1 ≤ x 0 ∧ x 0 ≤ L + 1) ∧ -(T + 2 + K + 1) ≤ x 1 ∧ x 1 ≤ 0 := fun x => by
    rw [hGdef, Set.Finite.mem_toFinset]
    rfl
  have hGs : Sep (G : Set R2d) := hks.mono fun x hx => ((mG x).1 hx).1
  have a1 := ramp_le_sum (s := s) (V := V) hP (T := T + 2) (K := K) (L := L) (by linarith) k0 hL G fun x hx h1 h2 h3 => (mG x).2 ⟨hx, ⟨h1, h2⟩, h3, hx.2.1⟩
  have a2 := h.W_le hP hβ M (T + 2 + K)
  rw [← hLdef] at a2
  have nk : ∀ k : ℝ, ∑ x ∈ G, near k x ≤ 4 / 3 * ((L + 2 + 1) * (4 + 1)) := fun k => by
    unfold near
    rw [Finset.sum_boole]
    refine card_rect_le (x₀ := -1) (y₀ := -k - 2) (hGs.mono fun x hx => (Finset.mem_filter.1 hx).1) (by linarith) (by norm_num) fun x hx => ?_
    obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, ⟨g1, g2⟩, -⟩ := (mG x).1 hx
    rw [abs_le] at hk
    exact ⟨⟨g1, by linarith⟩, by linarith [hk.2], by linarith [hk.1]⟩
  have a3 : ∑ x ∈ G, (∫ z in Exchange.cellAt P x, ramp (T + 2) K (-z 1)) ≤ √3 / 2 * ∑ x ∈ G, ramp (T + 2) K (-x 1) + 14 * (L / K) + 42 := by
    refine (Finset.sum_le_sum fun x _ => mean_le hP k0 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ x ∈ G, near (T + 2) x + ∑ x ∈ G, near (T + 2 + K) x) * (1 / K) ≤ (14 * L + 42) * (1 / K) :=
      mul_le_mul_of_nonneg_right (by linarith [nk (T + 2), nk (T + 2 + K)]) (by positivity)
    have h2 : (14 * L + 42) * (1 / K) = 14 * (L / K) + 42 * (1 / K) := by ring
    have h3 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    linarith
  have ends : ∀ (x₀ : ℝ) (B : Finset R2d), B ⊆ G → (∀ x ∈ B, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (B.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (T + 2 + K + 1 + 1)) := fun x₀ B hB hx₀ => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(T + 2 + K + 1)) (hGs.mono fun x hx => hB hx) (by norm_num) (by linarith) fun x hx => ?_
    obtain ⟨-, -, g1, g2⟩ := (mG x).1 (hB hx)
    exact ⟨hx₀ x hx, g1, by linarith⟩
  set G₁ := G.filter fun x => 0 ≤ x 0 ∧ x 0 < L with hG₁
  have a4 : ∑ x ∈ G, ramp (T + 2) K (-x 1) ≤ ∑ x ∈ G₁, ramp (T + 2) K (-x 1) + 6 * (T + K + 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not G (fun x => 0 ≤ x 0 ∧ x 0 < L)]
    have h1 := ends (-1) (G.filter fun x => x 0 < 0) (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨((mG x).1 hx).2.1.1, by linarith⟩
    have h2 := ends L (G.filter fun x => L ≤ x 0) (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2, ((mG x).1 hx).2.1.2⟩
    have h3 : G.filter (fun x => ¬(0 ≤ x 0 ∧ x 0 < L)) ⊆ (G.filter fun x => x 0 < 0) ∪ G.filter fun x => L ≤ x 0 := by
      intro x hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      rcases lt_or_ge (x 0) 0 with h5 | h5
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h5⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, not_lt.1 fun h6 => h4 ⟨h5, h6⟩⟩)
    have h4 : ((G.filter fun x => ¬(0 ≤ x 0 ∧ x 0 < L)).card : ℝ) ≤ (G.filter fun x => x 0 < 0).card + (G.filter fun x => L ≤ x 0).card := by
      exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 := Rep.sum_ramp_le_card (G.filter fun x => ¬(0 ≤ x 0 ∧ x 0 < L)) (T + 2) K
    linarith
  have a5 : ∑ x ∈ G₁, ramp (T + 2) K (-x 1) + M * V.card ≤ Rep.rampSum (wall τ V s) (T + 2) K 0 L := by
    have h1 : ((M : ℝ) * V.card) = ∑ q ∈ laidPts V s M, ramp (T + 2) K (-q 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun q hq => ?_]
      · rw [Finset.sum_const, h.card_laidPts, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      · obtain ⟨j, -, p, hp, rfl⟩ := mem_laidPts.1 hq
        rw [add_one_coord]
        exact ramp_eq_one k0 (by linarith [(h.box p hp).2.1])
    have hdis : Disjoint (G₁.filter fun x => -(T + 2 + K) ≤ x 1) (laidPts V s M) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      have h2 := ((mG x).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
      obtain ⟨j, -, p, hp, hxp⟩ := mem_laidPts.1 hx2
      have h3 := h2.2.2 x ⟨j, p, hp, hxp⟩
      rw [dist_self] at h3
      linarith
    have h2 : ∑ x ∈ G₁, ramp (T + 2) K (-x 1) = ∑ x ∈ G₁.filter (fun x => -(T + 2 + K) ≤ x 1), ramp (T + 2) K (-x 1) := by
      refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
      by_contra hc
      exact hx (ramp_eq_zero k0 (by linarith [not_le.1 hc]))
    rw [h1, h2, ← Finset.sum_union hdis, Rep.rampSum_eq hw.1 hw.2.1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Rep.mem_pts hw.1 hw.2.1).2 ?_) fun x _ _ => ramp_nonneg _ _ _
    rw [zero_add]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, h4, h5⟩ := Finset.mem_filter.1 hx
      exact ⟨Or.inr ((mG x).1 hx).1, h4, h5, h3⟩
    · obtain ⟨j, hj, p, hp, rfl⟩ := mem_laidPts.1 hx
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.box p hp
      have h3 : ((j : ℝ) + 1) * (N + S + 8) ≤ L := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by linarith [h.hN, h.hS])
      have h4 : 0 ≤ (j : ℝ) * (N + S + 8) := mul_nonneg (Nat.cast_nonneg _) (by linarith [h.hN, h.hS])
      rw [add_zero_coord, add_one_coord]
      exact ⟨Or.inl ⟨j, p, hp, rfl⟩, by linarith [h.lo j], by linarith [h.hi j], by linarith⟩
  rw [Rep.stretchCost_eq]
  have h30 : 0 ≤ √3 / 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left a4 h30
  have b2 := mul_le_mul_of_nonneg_left a5 h30
  have b3 : √3 / 2 * (6 * (T + K + 4)) ≤ 6 * (T + K + 4) := mul_le_of_le_one_left (by linarith) Exchange.half_sqrt3_le
  have b4 : (M : ℝ) * ((N + S + 8) * (√3 / 4) + (β + S + 2 - √3 / 2 * V.card)) = L * (√3 / 4) + M * (β + S + 2) - √3 / 2 * (M * V.card) := by
    rw [hLdef]
    ring
  rw [b4]
  linarith
theorem Laid.w_le (h : Laid V N T S s) {P : Set R2d} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) :
    (w τ - √3 / 4) * (N + S + 8) ≤ β + S + 2 - √3 / 2 * V.card := by
  have hP1 : 1 ≤ N + S + 8 := by linarith [h.hN, h.hS]
  have hP0 : 0 < N + S + 8 := by linarith
  set g := (β + S + 2 - √3 / 2 * V.card) / (N + S + 8) with hg
  have hg1 : g * (N + S + 8) = β + S + 2 - √3 / 2 * V.card := div_mul_cancel₀ _ hP0.ne'
  suffices hw : w τ ≤ √3 / 4 + g by
    rw [← hg1]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := max 1 (69 / ε) with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  have k0 : 0 < K := by linarith
  have hKε : 69 / K ≤ ε := by
    have h1 : 69 / ε ≤ K := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ k0]
    linarith
  have hT := h.hT
  set E := 42 + 6 * (T + K + 4) with hE
  have h1 := costLE_of_stretches (c := √3 / 4 + g + 15 / K) (h.isWall τ) (by linarith) le_rfl hK fun M₀ => by
    set M := ⌈max M₀ (K * E)⌉₊ with hM
    have m1 : max M₀ (K * E) ≤ M := Nat.le_ceil _
    have m2 : (M : ℝ) * 1 ≤ M * (N + S + 8) := mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg _)
    refine ⟨0, M * (N + S + 8), by linarith [le_max_left M₀ (K * E)], (h.cost_le hP hβ hK M).trans ?_⟩
    have m3 : E ≤ M * (N + S + 8) / K := by
      rw [le_div_iff₀ k0]
      linarith [le_max_right M₀ (K * E)]
    have m4 : (√3 / 4 + g + 15 / K) * (M * (N + S + 8)) =
        M * ((N + S + 8) * (√3 / 4) + g * (N + S + 8)) + 14 * (M * (N + S + 8) / K) + M * (N + S + 8) / K := by ring
    rw [m4, hg1]
    linarith
  have h2 := w_le_of_mem wallPacking ⟨0, _, h1⟩
  have h3 : 15 / K + 54 / K = 69 / K := by ring
  linarith
end Pc
theorem wallOfPieces : WallOfPieces := by
  refine ⟨7, by norm_num, fun τ P V N T S β _ hP hV hN hT hS hbox hslide => ?_⟩
  choose s h1 h2 h3 using fun j : ℕ => hslide 0 (j * (N + S + 8) + 4)
  have h : Pc.Laid V N T S s := ⟨hV, hN, hT, hS, hbox, h1, h2⟩
  have h4 := h.w_le hP h3
  have h5 := w_nonneg τ
  have h6 := Exchange.half_sqrt3_le
  have h7 : -(1 / 2) * (S + 8) ≤ (w τ - √3 / 4) * (S + 8) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith
end
end Rim
end E99Hoop
end

section -- E99Hoop.Lattice.Rigid
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
structure Site (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z : R2d) (μ : ℝ) : Prop where
  del : IsDelaunay Y 𝒯
  clean : CleanOn 𝒯 (Metric.closedBall z 50)
  ex_le : exMeet 𝒯 (Metric.closedBall z 50) ≤ μ
  small : μ ≤ 1 / 20
theorem exMeet_nonneg {𝒯 : Finset (Finset R2d)} {U : Set R2d} (h : CleanOn 𝒯 U) : 0 ≤ exMeet 𝒯 U := by
  classical
  refine Finset.sum_nonneg fun T hT => ?_
  rw [Finset.mem_filter] at hT
  exact (h.1 T hT.1 hT.2).exF_nonneg
theorem exF_le_exMeet {𝒯 : Finset (Finset R2d)} {U : Set R2d} (h : CleanOn 𝒯 U) {T : Finset R2d} (hT : T ∈ 𝒯) (hU : (hull T ∩ U).Nonempty) :
    exF T ≤ exMeet 𝒯 U := by
  classical
  refine Finset.single_le_sum (f := exF) (fun S hS => ?_) (Finset.mem_filter.2 ⟨hT, hU⟩)
  rw [Finset.mem_filter] at hS
  exact (h.1 S hS.1 hS.2).exF_nonneg
namespace Site
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z : R2d} {μ : ℝ}
theorem nonneg (h : Site Y 𝒯 z μ) : 0 ≤ μ := (exMeet_nonneg h.clean).trans h.ex_le
theorem adm (h : Site Y 𝒯 z μ) {T : Finset R2d} (hT : T ∈ 𝒯) {t : R2d} (ht : t ∈ T) (hd : dist t z ≤ 50) : AdmissibleF T ∧ exF T ≤ μ := by
  have hU : (hull T ∩ Metric.closedBall z 50).Nonempty := ⟨t, subset_convexHull ℝ _ (Finset.mem_coe.2 ht), Metric.mem_closedBall.2 hd⟩
  exact ⟨h.clean.1 T hT hU, (exF_le_exMeet h.clean hT hU).trans h.ex_le⟩
theorem across (h : Site Y 𝒯 z μ) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c) (hd : dist a z ≤ 45) :
    ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  refine h.del.exists_across_of_cover hT h1 (left_mem_segment ℝ a b) fun x hx => ?_
  obtain ⟨y, hy, hyx⟩ := coverOfClean Y 𝒯 _ x h.del h.clean (Metric.mem_closedBall.2 (by linarith [dist_triangle x a z]))
  exact ⟨y, hy, by rwa [dist_comm]⟩
theorem acute (h : Site Y 𝒯 z μ) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c) (hd : dist a z ≤ 45) :
    0 < inner ℝ (a - c) (b - c) := by
  obtain ⟨T', hT', d, h2⟩ := h.across hT h1 hd
  obtain ⟨hA, he⟩ := h.adm hT h1.ha (by linarith)
  obtain ⟨hA', he'⟩ := h.adm hT' h2.hb (by linarith)
  exact not_obtuse h.del hT hT' h1 h2 hA hA' (he.trans h.small) (he'.trans h.small)
theorem tight (h : Site Y 𝒯 z μ) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c) (hd : dist a z ≤ 43) : Tight a b c μ := by
  obtain ⟨hA, he⟩ := h.adm hT h1.ha (by linarith)
  have hb : dist b z ≤ 45 := by linarith [dist_triangle b a z, hA.dist_le_two h1.hb h1.ha]
  have hc : dist c z ≤ 45 := by linarith [dist_triangle c a z, hA.dist_le_two h1.hc h1.ha]
  exact sides_of_acute h1 hA he h.small (h.acute hT h1 (by linarith)) (h.acute hT h1.rotate hb) (h.acute hT h1.rotate.rotate hc)
end Site
def Tr (𝒯 : Finset (Finset R2d)) (p q r : R2d) (ε : ℝ) : Prop :=
  ∃ T ∈ 𝒯, ∃ a b c, TriOf T a b c ∧ dist a p ≤ ε ∧ dist b q ≤ ε ∧ dist c r ≤ ε
namespace Tr
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z p q r s : R2d} {μ ε ε' : ℝ}
theorem rotate (h : Tr 𝒯 p q r ε) : Tr 𝒯 q r p ε := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨T, hT, b, c, a, h1.rotate, h3, h4, h2⟩
theorem mono (h : Tr 𝒯 p q r ε) (he : ε ≤ ε') : Tr 𝒯 p q r ε' := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨T, hT, a, b, c, h1, h2.trans he, h3.trans he, h4.trans he⟩
theorem across (h : Tr 𝒯 p q r ε) (hS : Site Y 𝒯 z μ) (hp : dist p z ≤ 39) (he : ε ≤ 1) (hs : tip q p = s) : Tr 𝒯 q p s (3 * ε + 15 * μ) := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  have ha : dist a z ≤ 40 := by linarith [dist_triangle a p z]
  have hb : dist b z ≤ 42 := by linarith [dist_triangle b a z, (hS.adm hT h1.ha (by linarith)).1.dist_le_two h1.hb h1.ha]
  obtain ⟨T', hT', d, h5⟩ := hS.across hT h1 (by linarith)
  have h6 := hS.tight hT' h5 (by linarith)
  have h0 := hS.nonneg
  have h7 : 0 ≤ ε := dist_nonneg.trans h2
  refine ⟨T', hT', b, a, d, h5, by linarith, by linarith, ?_⟩
  rw [← hs]
  exact apex_close h6 h0 h3 h2
end Tr
def Pt (θ : ℝ) (o : R2d) (i j : ℝ) : R2d := o + (i • e θ + j • e (θ + π / 3))
theorem tip_Pt (θ : ℝ) (o : R2d) (a b c d : ℝ) : tip (Pt θ o a b) (Pt θ o c d) = Pt θ o (a - (d - b)) (c - a + d) := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply ext2
  · simp only [tip, Pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(d - b) * Real.cos θ / 4) * hs
  · simp only [tip, Pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(d - b) * Real.sin θ / 4) * hs
theorem tip_Pt_eq {θ : ℝ} {o : R2d} {a b c d i j : ℝ} (h1 : a - (d - b) = i) (h2 : c - a + d = j) :
    tip (Pt θ o a b) (Pt θ o c d) = Pt θ o i j := by
  rw [tip_Pt, h1, h2]
def Up (𝒯 : Finset (Finset R2d)) (θ : ℝ) (o : R2d) (i j ε : ℝ) : Prop := Tr 𝒯 (Pt θ o i j) (Pt θ o (i + 1) j) (Pt θ o i (j + 1)) ε
section Moves
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z o : R2d} {μ θ i j ε : ℝ}
theorem dist_Pt_le (θ : ℝ) (o z : R2d) (a b : ℝ) : dist (Pt θ o a b) z ≤ |a| + |b| + dist o z := by
  have h1 := norm_add_le (a • e θ) (b • e (θ + π / 3))
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : dist (Pt θ o a b) o = ‖a • e θ + b • e (θ + π / 3)‖ := by rw [dist_eq_norm, Pt, add_sub_cancel_left]
  linarith [dist_triangle (Pt θ o a b) o z]
theorem near_Pt (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) {a b : ℝ} (ha : |a - i| ≤ 2) (hb : |b - j| ≤ 2) : dist (Pt θ o a b) z ≤ 39 := by
  have h1 := dist_Pt_le θ o z a b
  have h2 := abs_sub_abs_le_abs_sub a i
  have h3 := abs_sub_abs_le_abs_sub b j
  linarith
theorem Up.right (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o (i + 1) j (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate h).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i + 1 + 1) (j := j) (by ring) (by ring))
  exact h2.rotate.mono (by linarith)
theorem Up.left (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o (i - 1) j (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate (Tr.rotate h)).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i - 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i - 1) (j := j) (by ring) (by ring))
  have h3 := h2.rotate.rotate.mono (by linarith : 3 * (3 * ε + 15 * μ) + 15 * μ ≤ 9 * ε + 60 * μ)
  rw [Up, sub_add_cancel]
  exact h3
theorem Up.up (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o i (j + 1) (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate h).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i) (j := j + 1 + 1) (by ring) (by ring))
  exact h2.mono (by linarith)
theorem Up.down (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o i (j - 1) (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := Tr.across h hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j - 1) (by ring) (by ring))
  have h2 := h1.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i) (j := j - 1) (by ring) (by ring))
  have h3 := h2.rotate.rotate.mono (by linarith : 3 * (3 * ε + 15 * μ) + 15 * μ ≤ 9 * ε + 60 * μ)
  rw [Up, sub_add_cancel]
  exact h3
end Moves
theorem abs_cast_natAbs (i : ℤ) : (i.natAbs : ℝ) = |(i : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]
theorem walk {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z o : R2d} {μ θ : ℝ} (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2)
    (hμ : 60 * 10 ^ 16 * μ ≤ 1 / 10) (h0 : Up 𝒯 θ o 0 0 (60 * μ)) :
    ∀ n : ℕ, n ≤ 16 → ∀ i j : ℤ, i.natAbs + j.natAbs ≤ n → Up 𝒯 θ o i j (60 * 10 ^ n * μ) := by
  have hμ0 := hS.nonneg
  intro n
  induction n with
  | zero =>
    intro _ i j hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa using h0
  | succ n ih =>
    intro hn i j hij
    have ih' := ih (by omega)
    have p1 : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
    have p2 : (10 : ℝ) ^ n ≤ 10 ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have p3 : (10 : ℝ) ^ n * μ ≤ 10 ^ 15 * μ := mul_le_mul_of_nonneg_right p2 hμ0
    have p4 : 1 * μ ≤ 10 ^ n * μ := mul_le_mul_of_nonneg_right p1 hμ0
    have he : 3 * (60 * 10 ^ n * μ) + 15 * μ ≤ 1 := by linarith
    have he0 : 0 ≤ 60 * 10 ^ n * μ := by positivity
    have hstep : 9 * (60 * 10 ^ n * μ) + 60 * μ ≤ 60 * 10 ^ (n + 1) * μ := by
      rw [pow_succ]
      linarith
    have hb : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → |(a : ℝ)| + |(b : ℝ)| ≤ 16 := by
      intro a b hab
      rw [← abs_cast_natAbs, ← abs_cast_natAbs]
      exact_mod_cast (by omega : a.natAbs + b.natAbs ≤ 16)
    rcases lt_trichotomy i 0 with hi | hi | hi
    · have hk : (i + 1).natAbs + j.natAbs ≤ n := by omega
      have h1 := (ih' (i + 1) j hk).left hS ho (hb _ _ hk) he he0
      rw [Int.cast_add, Int.cast_one, add_sub_cancel_right] at h1
      exact Tr.mono h1 hstep
    · rcases lt_trichotomy j 0 with hj | hj | hj
      · have hk : i.natAbs + (j + 1).natAbs ≤ n := by omega
        have h1 := (ih' i (j + 1) hk).down hS ho (hb _ _ hk) he he0
        rw [Int.cast_add, Int.cast_one, add_sub_cancel_right] at h1
        exact Tr.mono h1 hstep
      · exact Tr.mono (ih' i j (by omega)) (by linarith)
      · have hk : i.natAbs + (j - 1).natAbs ≤ n := by omega
        have h1 := (ih' i (j - 1) hk).up hS ho (hb _ _ hk) he he0
        rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h1
        exact Tr.mono h1 hstep
    · have hk : (i - 1).natAbs + j.natAbs ≤ n := by omega
      have h1 := (ih' (i - 1) j hk).right hS ho (hb _ _ hk) he he0
      rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h1
      exact Tr.mono h1 hstep
theorem start {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z : R2d} {μ : ℝ} (hS : Site Y 𝒯 z μ) :
    ∃ (θ : ℝ) (o : R2d), dist o z ≤ 2 ∧ Up 𝒯 θ o 0 0 (60 * μ) := by
  have hz : z ∈ Metric.closedBall z 50 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hS.clean.2 hz)
  obtain ⟨a, b, c, h1⟩ := hS.del.exists_triOf hT
  have hA := hS.clean.1 T hT ⟨z, hzT, hz⟩
  have ha : dist a z ≤ 2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 h1.ha)) hzT
  have ht := hS.tight hT h1 (by linarith)
  have hμ := hS.nonneg
  obtain ⟨d1, d2⟩ := ht.ab
  have hd0 : (0 : ℝ) ≤ dist a b := dist_nonneg
  have d3 : 1 ≤ dist a b := (one_le_sq_iff₀ hd0).1 d1
  have d4 : dist a b ≤ 1 + 15 * μ := by nlinarith
  have hn : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have hn0 : ‖b - a‖ ≠ 0 := by rw [hn]; linarith
  obtain ⟨θ, -, hθ⟩ := exists_e_eq (v := ‖b - a‖⁻¹ • (b - a)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0])
  have hb : dist b (a + e θ) ≤ 15 * μ := by
    have e1 : b - (a + e θ) = (‖b - a‖ - 1) • e θ := by
      rw [sub_smul, one_smul, ← hθ, smul_smul, mul_inv_cancel₀ hn0, one_smul]
      abel
    rw [dist_eq_norm, e1, norm_smul, norm_e, mul_one, hn, Real.norm_of_nonneg (by linarith)]
    linarith
  have hc := apex_close ht hμ (a' := a) (by rw [dist_self]; positivity) hb
  rw [tip_add_e] at hc
  refine ⟨θ, a, ha, T, hT, a, b, c, h1, ?_, ?_, ?_⟩
  · simp [Pt, hμ]
  · simp only [Pt, zero_add, one_smul, zero_smul, add_zero]
    linarith
  · simp only [Pt, zero_add, one_smul, zero_smul]
    linarith
theorem locRigid : LocRigid := by
  refine ⟨600 * 10 ^ 16, by norm_num, fun Y 𝒯 z hsep h hc => ?_⟩
  have hμ0 := exMeet_nonneg hc
  set μ := exMeet 𝒯 (Metric.closedBall z 50) with hμ
  by_cases hbig : 1 ≤ 600 * 10 ^ 16 * μ
  · refine ⟨0, 0, fun y _ _ => ?_, fun p _ hd => ?_⟩
    · obtain ⟨s, hs, hd⟩ := unitLattice_cover 0 0 y
      exact ⟨s, hs, hd.trans hbig⟩
    · obtain ⟨y, hy, hd'⟩ := coverOfClean Y 𝒯 _ p h hc (Metric.mem_closedBall.2 (by linarith))
      exact ⟨y, hy, by rw [dist_comm]; exact hd'.trans hbig⟩
  push Not at hbig
  have hS : Site Y 𝒯 z μ := ⟨h, hc, le_rfl, by linarith⟩
  obtain ⟨θ, o, ho, h0⟩ := start hS
  have hw := walk hS ho (by linarith) h0 16 le_rfl
  have key : ∀ s ∈ unitLattice θ o, dist s z ≤ 6 → ∃ y ∈ Y, dist y s ≤ 60 * 10 ^ 16 * μ := by
    rintro s ⟨i, j, rfl⟩ hd
    have h1 : ‖(i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3)‖ ≤ 8 := by
      have := dist_triangle_right (o + ((i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3))) o z
      rw [dist_eq_norm _ o, add_sub_cancel_left] at this
      linarith
    have h2 : (i : ℝ) ^ 2 + i * j + (j : ℝ) ^ 2 ≤ 64 := by
      rw [← norm_sq_lat θ]
      nlinarith [norm_nonneg ((i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3))]
    have h3 : |(i : ℝ)| + |(j : ℝ)| ≤ 16 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      have h4 : -(|(i : ℝ)| * |(j : ℝ)|) ≤ i * j := by rw [← abs_mul]; exact neg_abs_le _
      nlinarith [sq_abs (i : ℝ), sq_abs (j : ℝ), sq_nonneg (|(i : ℝ)| - |(j : ℝ)|)]
    have h5 : i.natAbs + j.natAbs ≤ 16 := by
      rw [← abs_cast_natAbs, ← abs_cast_natAbs] at h3
      exact_mod_cast h3
    obtain ⟨T, hT, a, b, c, t1, t2, -, -⟩ := hw i j h5
    exact ⟨a, (h.triple T hT).1 t1.ha, t2⟩
  refine ⟨θ, o, fun y hy hd => ?_, fun p hp hd => ?_⟩
  · obtain ⟨s, hs, hd2⟩ := site_within θ o y
    have hd3 : dist y s ≤ 0.87 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    obtain ⟨y', hy', hd4⟩ := key s hs (by linarith [dist_triangle_left s z y])
    have e1 : y = y' := hsep.eq_of_dist_lt hy hy' (by linarith [dist_triangle_right y y' s])
    subst e1
    exact ⟨s, hs, by linarith⟩
  · obtain ⟨y, hy, hd2⟩ := key p hp (by linarith)
    exact ⟨y, hy, by rw [dist_comm]; linarith⟩
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Chain
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem p936_clean_sub {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (hUV : U ⊆ V) (h : CleanOn 𝒯 V) : CleanOn 𝒯 U :=
  ⟨fun T hT hn => h.1 T hT (hn.mono (Set.inter_subset_inter_right _ hUV)), hUV.trans h.2⟩
theorem p936_exMeet_sub {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (hUV : U ⊆ V) (h : CleanOn 𝒯 V) : exMeet 𝒯 U ≤ exMeet 𝒯 V := by
  classical
  unfold exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.mono (Set.inter_subset_inter_right _ hUV)⟩
  · intro T hT _
    rw [Finset.mem_filter] at hT
    exact (h.1 T hT.1 hT.2).exF_nonneg
set_option maxHeartbeats 1600000 in
theorem chain_of_disk (h : OneLatticeDiskLarge) : OneLatticeChain := by
  intro σ hσ ε hε κ₀ hκ N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, one_pos, fun Y 𝒯 c r H _ _ _ _ _ _ => ⟨0, 0, ∅, ∅, ?_, ?_, ?_, ?_⟩⟩
    · simp; positivity
    · simp; positivity
    · intro y hy
      simp at hy
    · intro y hy
      simp at hy
  by_cases hκ1 : κ₀ ≤ 1
  swap
  · refine ⟨1, one_pos, fun Y 𝒯 c r H hH _ _ hr _ _ => ?_⟩
    exfalso
    obtain ⟨h1, h2⟩ := hr 0 hN
    rw [not_le] at hκ1
    norm_num at hH
    nlinarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨σ₀, hσ₀, hσ₀σ, hσ₀1⟩ : ∃ σ₀ > 0, σ₀ ≤ σ ∧ σ₀ ≤ 1 / 4 := ⟨min σ (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  set D : ℝ := 2 * N + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := 72 * N * (1 + D) * (D + 3) / κ₀ with hK
  have hK0 : 0 ≤ K := by positivity
  set σ' : ℝ := σ₀ / (2 * K + 25) with hσ'
  have hσ'0 : 0 < σ' := by positivity
  have hσ'K : σ' * (2 * K + 25) = σ₀ := by
    rw [hσ']
    field_simp
  have hKσ : 0 ≤ K * σ' := by positivity
  obtain ⟨ε', hε', hε'1, hε'2⟩ : ∃ ε' > 0, ε' ≤ κ₀ ^ 2 / 100 ∧ ε' ≤ ε / (2 * N) :=
    ⟨min (κ₀ ^ 2 / 100) (ε / (2 * N)), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ϑ', hϑ', H₀, h⟩ := h σ' hσ'0 ε' hε'
  set Hb : ℝ := 1 + |H₀| / κ₀ + 100 / κ₀ + 32 * N / ε with hHb
  have hHb0 : 0 < Hb := by positivity
  refine ⟨min (ϑ' * κ₀) (1 / Hb), by positivity, ?_⟩
  intro Y 𝒯 c r H hH hY h𝒯 hr hc hcl
  have hϑ0 : 0 < min (ϑ' * κ₀) (1 / Hb) := by positivity
  have hHH : Hb ≤ H := ((le_one_div hϑ0 hHb0).1 (min_le_right _ _)).trans hH
  have a1 : 0 ≤ |H₀| / κ₀ := by positivity
  have a2 : 0 ≤ 100 / κ₀ := by positivity
  have a3 : 0 ≤ 32 * N / ε := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH2 : H₀ ≤ κ₀ * H := by
    have h1 : |H₀| / κ₀ ≤ H := by linarith
    rw [div_le_iff₀ hκ] at h1
    linarith [le_abs_self H₀]
  have hH3 : 100 ≤ κ₀ * H := by
    have h1 : 100 / κ₀ ≤ H := by linarith
    rw [div_le_iff₀ hκ] at h1
    linarith
  have hH4 : 32 * N ≤ ε * H := by
    have h1 : 32 * N / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hex : ∀ j < N, ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall (c j) (r j)) σ' (ε' * H ^ 2) := by
    intro j hj
    obtain ⟨r1, r2⟩ := hr j hj
    have h1 : exMeet 𝒯 (Metric.closedBall (c j) (r j)) ≤ ϑ' * r j := by
      refine (hcl j hj).2.trans ?_
      calc _ ≤ ϑ' * κ₀ * H := by gcongr; exact min_le_left _ _
        _ = ϑ' * (κ₀ * H) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨θ, o, hf⟩ := h Y 𝒯 (c j) (r j) (hH2.trans r1) hY h𝒯 (hcl j hj).1 h1
    refine ⟨θ, o, hf.mono subset_rfl le_rfl ?_⟩
    have : 0 ≤ r j := by linarith
    gcongr
  choose! θ o hfit using hex
  have hz : ∀ j < N, 0 < j → ∃ i < j, ∃ z, Metric.closedBall z (κ₀ * H) ⊆ Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j) ∧
      dist z (c i) ≤ H ∧ dist z (c j) ≤ H := by
    intro j hj hj0
    obtain ⟨i, hi, z, hz⟩ := hc j hj hj0
    have h1 := hz (Metric.mem_closedBall_self (by positivity))
    exact ⟨i, hi, z, hz, (Metric.mem_closedBall.1 h1.1).trans (hr i (hi.trans hj)).2, (Metric.mem_closedBall.1 h1.2).trans (hr j hj).2⟩
  have hcen : ∀ j < N, dist (c j) (c 0) ≤ 2 * j * H := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · obtain ⟨i, hi, z, -, z1, z2⟩ := hz j hj hj0
        have h1 := ih i hi (hi.trans hj)
        have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
        have h3 := dist_triangle (c j) (c i) (c 0)
        have h4 := dist_triangle_left (c j) (c i) z
        nlinarith
  have hcenN : ∀ j < N, dist (c j) (c 0) ≤ 2 * N * H := by
    intro j hj
    have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    refine (hcen j hj).trans ?_
    gcongr
  set s : ℝ := 2 * N * (36 * σ' / (κ₀ * H) * (1 + D)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsK : s * (H * (D + 3)) = K * σ' := by
    rw [hs, hK]
    field_simp
    ring
  have hs1 : s * (H * (D + 3)) ≤ σ₀ / 2 := by
    rw [hsK]
    linarith
  have hs2 : s ≤ 1 := by
    have h1 : 1 ≤ H * (D + 3) := by nlinarith
    nlinarith
  have hrel := rel_chain (Y := Y) (θ := θ) (o := o) (c₀ := c 0) (ρ := κ₀ * H) (σ := σ') (H := H) (D := D) (N := N) hH3 hσ'0.le (by linarith)
    (by nlinarith) hD0 hs2 (by
      intro j hj hj0
      obtain ⟨i, hi, z, hzs, z1, z2⟩ := hz j hj hj0
      have h1 : ε' * H ^ 2 ≤ (κ₀ * H) ^ 2 / 100 := by
        calc _ ≤ κ₀ ^ 2 / 100 * H ^ 2 := by gcongr
          _ = _ := by ring
      refine ⟨i, hi, z, ?_, (hfit i (hi.trans hj)).mono (hzs.trans Set.inter_subset_left) le_rfl h1,
        (hfit j hj).mono (hzs.trans Set.inter_subset_right) le_rfl h1⟩
      have h2 := dist_triangle z (c j) (c 0)
      have h3 := hcenN j hj
      rw [hD]
      linarith)
  have hgl := glue_fits (Y := Y) (sep_unitLattice (θ 0) (o 0)) (Finset.range N) c r (fun j => unitLattice (θ j) (o j)) (c₀ := c 0) (H := H) (D := D)
    (s := s) (σ := σ₀) (σ' := σ') (m := ε' * H ^ 2) hH1 hσ₀1 (by linarith) hs0 hs1
    (fun j hj => ⟨by linarith [(hr j (Finset.mem_range.1 hj)).1], (hr j (Finset.mem_range.1 hj)).2⟩)
    (fun j hj => (hcenN j (Finset.mem_range.1 hj)).trans (by rw [hD]; linarith))
    (fun j hj => hfit j (Finset.mem_range.1 hj)) (fun j hj => hrel j (Finset.mem_range.1 hj))
  refine ⟨θ 0, o 0, hgl.mono (by simp only [Finset.mem_range]; exact subset_rfl) hσ₀σ ?_⟩
  rw [Finset.card_range]
  have h1 : (N : ℝ) * ε' ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε'2
    linarith
  have h2 : (N : ℝ) * ε' * H ^ 2 ≤ ε / 2 * H ^ 2 := by gcongr
  have h3 : 32 * N * H ≤ ε * H * H := by gcongr
  nlinarith
set_option maxHeartbeats 1600000 in
theorem disk_at {σ₀ ε a η σ' ε₁ ϑ₁ H₁ : ℝ} {n : ℕ} {P : Finset R2d} (hσ₀1 : σ₀ ≤ 1 / 4) (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    (ha2 : a ≤ ε / 32) (hη : η = a / 10) (hn2 : 2 ≤ n * η) (hPs : (P : Set R2d) ⊆ Metric.closedBall 0 (1 - a))
    (hPc : Metric.closedBall (0 : R2d) (1 - a) ⊆ ⋃ x ∈ P, Metric.ball x η) (hσ'0 : 0 < σ') (hσ'K : σ' * (2 * (1152 * (n + 1) / η) + 25) ≤ σ₀)
    (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1 / 40000) (hPε : (P.card : ℝ) * ε₁ ≤ ε / 4)
    (h : ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H : ℝ), H₁ ≤ H → Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) →
      exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ₁ * H → ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall c (H / 10)) σ' (ε₁ * H ^ 2)) :
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H : ℝ), 1 + |H₁| / a + 200 / η + 64 * P.card / ε + 32 / ε ≤ H →
      Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ₁ * a * H →
      ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ₀ (ε * H ^ 2) := by
  have hη0 : 0 < η := by rw [hη]; positivity
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hn2
      norm_num at hn2
    · exact h0
  set K : ℝ := 1152 * (n + 1) / η with hK
  have hK0 : 0 ≤ K := by positivity
  have hKσ : 0 ≤ K * σ' := by positivity
  intro Y 𝒯 c H hH hY h𝒯 hcl hexc
  have a1 : 0 ≤ |H₁| / a := by positivity
  have a2 : 0 ≤ 200 / η := by positivity
  have a3 : 0 ≤ 64 * P.card / ε := by positivity
  have a4 : 0 ≤ 32 / ε := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH2 : H₁ ≤ a * H := by
    have h1 : |H₁| / a ≤ H := by linarith
    rw [div_le_iff₀ ha] at h1
    linarith [le_abs_self H₁]
  have hH3 : 200 ≤ η * H := by
    have h1 : 200 / η ≤ H := by linarith
    rw [div_le_iff₀ hη0] at h1
    linarith
  have hH4 : 64 * P.card ≤ ε * H := by
    have h1 : 64 * P.card / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hH5 : 32 ≤ ε * H := by
    have h1 : 32 / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hex : ∀ q : R2d, dist q c ≤ (1 - a) * H → ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall q (η * H)) σ' (ε₁ * (a * H) ^ 2) := by
    intro q hq
    have hsub : Metric.closedBall q (a * H) ⊆ Metric.closedBall c H := Metric.closedBall_subset_closedBall' (by linarith)
    obtain ⟨θ, o, hf⟩ := h Y 𝒯 q (a * H) hH2 hY h𝒯 (p936_clean_sub hsub hcl) ((p936_exMeet_sub hsub hcl).trans (by linarith))
    refine ⟨θ, o, hf.mono ?_ le_rfl le_rfl⟩
    rw [hη, show a / 10 * H = a * H / 10 by ring]
  choose! θ o hfit using hex
  have hm1 : ε₁ * (a * H) ^ 2 ≤ (η * H / 2) ^ 2 / 100 := by
    calc _ ≤ 1 / 40000 * (a * H) ^ 2 := by gcongr
      _ = _ := by rw [hη]; ring
  set s : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * (36 * σ' / (η * H / 2) * (1 + 1)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsK : s * (H * (1 + 3)) = K * σ' := by
    rw [hs, hK]
    push_cast
    field_simp
    ring
  have hs1 : s * (H * (1 + 3)) ≤ σ₀ / 2 := by
    rw [hsK]
    linarith
  have hs2 : s ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hrel : ∀ q : R2d, dist q c ≤ (1 - a) * H → LatRel (unitLattice (θ c) (o c)) (unitLattice (θ q) (o q)) c H s ∧
      LatRel (unitLattice (θ q) (o q)) (unitLattice (θ c) (o c)) c H s := by
    intro q hq
    set pt : ℕ → R2d := fun j => c + ((j : ℝ) / n) • (q - c) with hpt
    have hpt0 : pt 0 = c := by simp [hpt]
    have hptn : pt n = q := by simp [hpt, div_self hn0.ne']
    have hptd : ∀ j < n + 1, dist (pt j) c ≤ (1 - a) * H := by
      intro j hj
      have h1 : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hj
      have h2 : (j : ℝ) / n ≤ 1 := (div_le_one hn0).2 h1
      have h3 : dist (pt j) c = (j : ℝ) / n * dist q c := by
        rw [dist_eq_norm, dist_eq_norm, hpt]
        simp only [add_sub_cancel_left]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [h3]
      calc _ ≤ 1 * dist q c := by gcongr
        _ ≤ _ := by linarith
    have hstep : ∀ j : ℕ, dist (pt (j + 1)) (pt j) ≤ η * H / 2 := by
      intro j
      have h1 : pt (j + 1) - pt j = (1 / (n : ℝ)) • (q - c) := by
        rw [hpt]
        push_cast
        module
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, one_div, inv_mul_le_iff₀ hn0]
      have h2 : dist q c ≤ H := by nlinarith
      nlinarith
    have h1 := rel_chain (Y := Y) (θ := fun j => θ (pt j)) (o := fun j => o (pt j)) (c₀ := c) (ρ := η * H / 2) (σ := σ') (H := H) (D := 1) (N := n + 1)
      (by linarith) hσ'0.le (by linarith) (by nlinarith) zero_le_one hs2 (by
        intro j hj hj0
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        refine ⟨i, Nat.lt_succ_self i, pt (i + 1), ?_, ?_, ?_⟩
        · have := hptd (i + 1) hj
          nlinarith
        · refine (hfit (pt i) (hptd i (by omega))).mono (Metric.closedBall_subset_closedBall' ?_) le_rfl hm1
          have := hstep i
          linarith
        · exact (hfit (pt (i + 1)) (hptd (i + 1) hj)).mono (Metric.closedBall_subset_closedBall (by linarith)) le_rfl hm1)
      n (Nat.lt_succ_self n)
    simp only [hpt0, hptn] at h1
    exact h1
  have hPd : ∀ q ∈ P, dist (c + H • q) c ≤ (1 - a) * H := by
    intro q hq
    have h1 := hPs hq
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hH0.le]
    nlinarith
  have hgl := glue_fits (Y := Y) (sep_unitLattice (θ c) (o c)) P (fun q => c + H • q) (fun _ => η * H) (fun q => unitLattice (θ (c + H • q)) (o (c + H • q)))
    (c₀ := c) (H := H) (D := 1) (s := s) (σ := σ₀) (σ' := σ') (m := ε₁ * (a * H) ^ 2) hH1 hσ₀1 (by linarith) hs0 hs1
    (fun q _ => ⟨by linarith, by nlinarith⟩) (fun q hq => (hPd q hq).trans (by nlinarith))
    (fun q hq => hfit _ (hPd q hq)) (fun q hq => hrel _ (hPd q hq))
  have hcov : Metric.closedBall c ((1 - a) * H) ⊆ ⋃ q ∈ P, Metric.closedBall (c + H • q) (η * H) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : H⁻¹ • (x - c) ∈ Metric.closedBall (0 : R2d) (1 - a) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hH0]
      linarith
    obtain ⟨q, hq, hd⟩ := Set.mem_iUnion₂.1 (hPc h1)
    refine Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hd
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 : x - (c + H • q) = H • (H⁻¹ • (x - c) - q) := by
      rw [smul_sub, smul_inv_smul₀ hH0.ne']
      abel
    rw [h2, norm_smul, Real.norm_of_nonneg hH0.le]
    nlinarith
  have hrg := fits_ring (H := H) hY (sep_unitLattice (θ c) (o c)) (by nlinarith) (by nlinarith) hcov hgl
  refine ⟨θ c, o c, hrg.mono subset_rfl le_rfl ?_⟩
  have h1 : (P.card : ℝ) * ε₁ ≤ ε / 4 := hPε
  have h2 : (P.card : ℝ) * (ε₁ * (a * H) ^ 2) ≤ ε / 4 * H ^ 2 := by
    have h3 : (a * H) ^ 2 ≤ H ^ 2 := by
      have : a * H ≤ H := by nlinarith
      gcongr
    calc _ = (P.card : ℝ) * ε₁ * (a * H) ^ 2 := by ring
      _ ≤ ε / 4 * H ^ 2 := by gcongr
  have h4 : 64 * P.card * H ≤ ε * H * H := by gcongr
  have h5 : 32 * H ≤ ε * H * H := by gcongr
  have h6 : 4 * (H + (1 - a) * H) * (H - (1 - a) * H + 1) ≤ 8 * H * (a * H + 1) := by
    have h7 : H - (1 - a) * H + 1 = a * H + 1 := by ring
    rw [h7]
    have h8 : 4 * (H + (1 - a) * H) ≤ 8 * H := by nlinarith
    gcongr
  have h9 : a * (H * H) ≤ ε / 32 * (H * H) := by gcongr
  nlinarith
end
end E99Hoop.Lat
end
