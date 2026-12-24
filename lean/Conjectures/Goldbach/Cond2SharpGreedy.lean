import Mathlib

theorem Conjectures.Goldbach.Cond2SharpGreedy : (∀ (I : Type) [Fintype I] [DecidableEq I] (c : I → ℝ) (p : ℝ) (k : ℕ),
  0 < p → p < 1 → 0 < k →
  ∃ s : Finset I, s.card = min k (Fintype.card I) ∧
    (∀ i ∈ s, ∀ j, j ∉ s → |c j| ≤ |c i|) ∧
    (∑ i ∈ Finset.univ \ s, |c i|)^p ≤
      p^p * (1-p)^(1-p) * (k : ℝ)^(p-1) * ∑ i, |c i|^p) := by
  intro I _ _ c p k hp0 hp1 hk0
  have h1p : 0 < 1 - p := by linarith
  have hpk : 0 ≤ p ^ p * (1 - p) ^ (1 - p) * (k : ℝ) ^ (p - 1) := by
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact Real.rpow_nonneg hp0.le p
    · exact Real.rpow_nonneg h1p.le (1 - p)
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) (p - 1)
  have hsum_nonneg : 0 ≤ ∑ i : I, |c i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (c i)) p
  have hrhs_nonneg : 0 ≤ p ^ p * (1 - p) ^ (1 - p) * (k : ℝ) ^ (p - 1) * ∑ i : I, |c i| ^ p :=
    mul_nonneg hpk hsum_nonneg
  have hex_top : ∀ m : ℕ, m ≤ Fintype.card I →
      ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, ∀ j, j ∉ s → |c j| ≤ |c i| := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨∅, Finset.card_empty, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨s, hscard, hstop⟩
      have hne : (Finset.univ \ s).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hscard]
        omega
      rcases Finset.exists_max_image (Finset.univ \ s) (fun i => |c i|) hne with ⟨a, ha_mem, ha_max⟩
      have ha_not : a ∉ s := (Finset.mem_sdiff.mp ha_mem).2
      refine ⟨insert a s, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha_not, hscard]
      · intro i hi j hj
        have hj_not_s : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        have hj_mem : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not_s⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact ha_max j hj_mem
        · exact hstop i his j hj_not_s
  rcases hex_top (min k (Fintype.card I)) (min_le_right k (Fintype.card I)) with ⟨s, hscard, hstop⟩
  refine ⟨s, hscard, hstop, ?_⟩
  by_cases hkc : Fintype.card I ≤ k
  · have hs_univ : s = Finset.univ := by
      refine Finset.eq_univ_of_card s ?_
      rw [hscard, min_eq_right hkc]
    rw [hs_univ, Finset.sdiff_self, Finset.sum_empty, Real.zero_rpow hp0.ne']
    exact hrhs_nonneg
  · push Not at hkc
    have hsk : s.card = k := by
      rw [hscard, min_eq_left hkc.le]
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image s (fun i => |c i|) hs_ne with ⟨i0, hi0_mem, hi0_min⟩
    set t : ℝ := |c i0|
    have ht_nonneg : 0 ≤ t := abs_nonneg (c i0)
    by_cases ht0 : t = 0
    · have htail0 : ∑ i ∈ Finset.univ \ s, |c i| = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : |c j| ≤ t := hstop i0 hi0_mem j (Finset.mem_sdiff.mp hj).2
        have hge : 0 ≤ |c j| := abs_nonneg (c j)
        linarith
      rw [htail0, Real.zero_rpow hp0.ne']
      exact hrhs_nonneg
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      set A : ℝ := (k : ℝ) * t ^ p
      set B : ℝ := ∑ j ∈ Finset.univ \ s, |c j| ^ p
      have hA_pos : 0 < A := mul_pos hk_pos (Real.rpow_pos_of_pos ht_pos p)
      have hB_nonneg : 0 ≤ B :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (c j)) p
      have hA_le : A ≤ ∑ i ∈ s, |c i| ^ p := by
        calc
          A = ∑ _i ∈ s, t ^ p := by
            simp only [A, Finset.sum_const, hsk, nsmul_eq_mul]
          _ ≤ ∑ i ∈ s, |c i| ^ p := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact Real.rpow_le_rpow ht_nonneg (hi0_min i hi) hp0.le
      have hAB_le : A + B ≤ ∑ i : I, |c i| ^ p := by
        have hsplit : B + ∑ i ∈ s, |c i| ^ p = ∑ i : I, |c i| ^ p :=
          Finset.sum_sdiff (Finset.subset_univ s)
        linarith
      have htail_le : ∑ j ∈ Finset.univ \ s, |c j| ≤ t ^ (1 - p) * B := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hle : |c j| ≤ t := hstop i0 hi0_mem j (Finset.mem_sdiff.mp hj).2
        by_cases hcj : |c j| = 0
        · rw [hcj]
          exact mul_nonneg (Real.rpow_nonneg ht_nonneg (1 - p))
            (Real.rpow_nonneg le_rfl p)
        · have hcj_pos : 0 < |c j| := lt_of_le_of_ne (abs_nonneg (c j)) (Ne.symm hcj)
          have hpow1 : |c j| ^ (1 - p) ≤ t ^ (1 - p) :=
            Real.rpow_le_rpow hcj_pos.le hle h1p.le
          calc
            |c j| = |c j| ^ (1 - p) * |c j| ^ p := by
              rw [← Real.rpow_add hcj_pos, sub_add_cancel, Real.rpow_one]
            _ ≤ t ^ (1 - p) * |c j| ^ p :=
              mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg hcj_pos.le p)
      have htail_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ s, |c j| :=
        Finset.sum_nonneg fun j _ => abs_nonneg (c j)
      have hpow_tail : (∑ j ∈ Finset.univ \ s, |c j|) ^ p ≤
          (k : ℝ) ^ (p - 1) * (A ^ (1 - p) * B ^ p) := by
        calc
          (∑ j ∈ Finset.univ \ s, |c j|) ^ p
              ≤ (t ^ (1 - p) * B) ^ p := Real.rpow_le_rpow htail_nonneg htail_le hp0.le
          _ = (t ^ (1 - p)) ^ p * B ^ p :=
            Real.mul_rpow (Real.rpow_nonneg ht_nonneg (1 - p)) hB_nonneg
          _ = (t ^ p) ^ (1 - p) * B ^ p := by
            rw [← Real.rpow_mul ht_nonneg, ← Real.rpow_mul ht_nonneg, mul_comm (1 - p) p]
          _ = (A / (k : ℝ)) ^ (1 - p) * B ^ p := by
            congr 2
            dsimp only [A]
            field_simp [hk_pos.ne']
          _ = (k : ℝ) ^ (p - 1) * (A ^ (1 - p) * B ^ p) := by
            rw [Real.div_rpow hA_pos.le hk_pos.le]
            have hkpow : ((k : ℝ) ^ (1 - p))⁻¹ = (k : ℝ) ^ (p - 1) := by
              rw [← Real.rpow_neg hk_pos.le]
              congr 1
              ring
            rw [div_eq_mul_inv, hkpow]
            ring
      have hamgm : A ^ (1 - p) * B ^ p ≤ p ^ p * (1 - p) ^ (1 - p) * (A + B) := by
        have h := Real.geom_mean_le_arith_mean2_weighted h1p.le hp0.le
          (div_nonneg hA_pos.le h1p.le) (div_nonneg hB_nonneg hp0.le) (by linarith)
        rw [Real.div_rpow hA_pos.le h1p.le, Real.div_rpow hB_nonneg hp0.le] at h
        have hrhs_eq : (1 - p) * (A / (1 - p)) + p * (B / p) = A + B := by
          field_simp [h1p.ne', hp0.ne']
        rw [hrhs_eq] at h
        have hdenom_pos : 0 < (1 - p) ^ (1 - p) * p ^ p :=
          mul_pos (Real.rpow_pos_of_pos h1p (1 - p)) (Real.rpow_pos_of_pos hp0 p)
        have hmul := mul_le_mul_of_nonneg_right h hdenom_pos.le
        have hlhs_eq : (A ^ (1 - p) / (1 - p) ^ (1 - p)) * (B ^ p / p ^ p) *
            ((1 - p) ^ (1 - p) * p ^ p) = A ^ (1 - p) * B ^ p := by
          have h1 : (1 - p) ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos h1p (1 - p)).ne'
          have h2 : p ^ p ≠ 0 := (Real.rpow_pos_of_pos hp0 p).ne'
          field_simp [h1, h2]
        rw [hlhs_eq] at hmul
        linarith
      calc
        (∑ j ∈ Finset.univ \ s, |c j|) ^ p
            ≤ (k : ℝ) ^ (p - 1) * (A ^ (1 - p) * B ^ p) := hpow_tail
        _ ≤ (k : ℝ) ^ (p - 1) * (p ^ p * (1 - p) ^ (1 - p) * (A + B)) :=
          mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hk_pos.le (p - 1))
        _ = p ^ p * (1 - p) ^ (1 - p) * (k : ℝ) ^ (p - 1) * (A + B) := by ring
        _ ≤ p ^ p * (1 - p) ^ (1 - p) * (k : ℝ) ^ (p - 1) * ∑ i : I, |c i| ^ p :=
          mul_le_mul_of_nonneg_left hAB_le hpk
