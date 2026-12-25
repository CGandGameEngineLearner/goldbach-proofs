import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

theorem Conjectures.Bsd.ShaAvSfArchGridBins : (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.SfArchGridBins) := by
  have h1 : ∀ x : ℝ, 1 ≤ x →
      ∃ m : ℕ, Conjectures.Bsd.ShaAvSfRestV1.ArchAct.IsDyadic m ∧ x ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * x := by
    intro x hx
    let k : ℕ := Nat.clog 2 ⌈x⌉₊
    refine ⟨2 ^ k, ⟨k, rfl⟩, ?_, ?_⟩
    · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hpow : ⌈x⌉₊ ≤ 2 ^ k := Nat.le_pow_clog (by decide) ⌈x⌉₊
      exact hceil.trans (by exact_mod_cast hpow)
    · by_cases hle1 : ⌈x⌉₊ ≤ 1
      · have hk0 : k = 0 := Nat.clog_of_right_le_one hle1 2
        rw [hk0]
        norm_num
        linarith
      · have hgt1 : 1 < ⌈x⌉₊ := lt_of_not_ge hle1
        have hkpos : 0 < k := Nat.clog_pos (by decide) hgt1
        have hlt : 2 ^ (k - 1) < ⌈x⌉₊ := by
          by_contra hle
          have hle' : ⌈x⌉₊ ≤ 2 ^ (k - 1) := Nat.le_of_not_lt hle
          have hk_le : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle'
          omega
        have hreal : ((2 ^ (k - 1) : ℕ) : ℝ) < x := Nat.lt_ceil.mp hlt
        have hsplit : (2 ^ k : ℕ) = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
        rw [hsplit]
        push_cast at hreal ⊢
        linarith
  have h2 : ∀ m n : ℕ,
      Conjectures.Bsd.ShaAvSfRestV1.ArchAct.IsDyadic m →
      Conjectures.Bsd.ShaAvSfRestV1.ArchAct.IsDyadic n → m ≤ n → m ∣ n := by
    rintro m n ⟨i, rfl⟩ ⟨j, rfl⟩ hle
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro R L D hR hL hD _ hbound
    have hx : 1 ≤ R * L ^ 5000 := by
      have hLp : 1 ≤ L ^ 5000 := one_le_pow₀ hL
      nlinarith
    obtain ⟨g, hg, hgx, hg2x⟩ := h1 (R * L ^ 5000) hx
    have hgD_real : (g : ℝ) ≤ (D : ℝ) := by linarith
    have hgD : g ≤ D := by exact_mod_cast hgD_real
    exact ⟨g, hg, hgx, hg2x, h2 g D hg hD hgD⟩
  · intro α β γ f g r hprob hloc hfin
    exact ⟨hloc, hfin, hprob⟩
  · intro dim m d hmd r hd hr _ _
    exact ⟨Nat.le_of_dvd hd hmd, by positivity⟩
