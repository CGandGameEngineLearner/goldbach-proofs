import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Bsd.ClosureC15GreenSubgroupUniqueness : (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] [CharZero K] (H : AddSubgroup (Conjectures.Bsd.SeedEcTower.Curve.Point E K)) (v₁ v₂ : Conjectures.Bsd.SeedPlace.Place K) (g₁ g₂ : H → ℝ) (C₁ C₂ : ℝ),
let x : H → K := fun P => Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K);
let y : H → K := fun P => Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K);
1 ≤ C₁ → 1 ≤ C₂ → g₁ 0 = 1 → g₂ 0 = 1 →
(∀ P : H, v₁.abs (x P) = v₂.abs (x P) ∧ v₁.abs (2 * y P) = v₂.abs (2 * y P) ∧ v₁.abs (3 * x P ^ 2 + (E.a : K)) = v₂.abs (3 * x P ^ 2 + (E.a : K))) →
(∀ P : H, 0 < g₁ P ∧ 0 < g₂ P ∧ g₁ P ^ 2 * max 1 (v₁.abs (x P)) ≤ C₁ ∧ 1 ≤ C₁ * (g₁ P ^ 2 * max 1 (v₁.abs (x P))) ∧ g₂ P ^ 2 * max 1 (v₂.abs (x P)) ≤ C₂ ∧ 1 ≤ C₂ * (g₂ P ^ 2 * max 1 (v₂.abs (x P)))) →
(∀ P : H, P ≠ 0 → (2 : ℕ) • P ≠ 0 → g₁ ((2 : ℕ) • P) = v₁.abs (2 * y P) * g₁ P ^ 4 ∧ g₂ ((2 : ℕ) • P) = v₂.abs (2 * y P) * g₂ P ^ 4) →
(∀ P : H, P ≠ 0 → (2 : ℕ) • P = 0 → v₁.abs (3 * x P ^ 2 + (E.a : K)) * g₁ P ^ 4 = 1 ∧ v₂.abs (3 * x P ^ 2 + (E.a : K)) * g₂ P ^ 4 = 1) →
let d : H → ℝ := fun P => Real.log (g₁ P) - Real.log (g₂ P);
(∀ P : H, |d P| ≤ (Real.log C₁ + Real.log C₂) / 2) ∧
(∀ P : H, d ((2 : ℕ) • P) = 4 * d P) ∧
(∀ (n : ℕ) (P : H), d ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * d P) ∧
g₁ = g₂) := by
  classical
  intro E K _ _ H v₁ v₂ g₁ g₂ C₁ C₂ x y hC₁ hC₂ hg₁0 hg₂0 habs hgb hdupl htriv d
  have hbnd (P : H) : |d P| ≤ (Real.log C₁ + Real.log C₂) / 2 := by
    obtain ⟨hg1, hg2, h3, h4, h5, h6⟩ := hgb P
    rw [← (habs P).1] at h5 h6
    have hM0 : (0 : ℝ) < max 1 (v₁.abs (x P)) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
    have hC1p : (0 : ℝ) < C₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hC₁
    have hC2p : (0 : ℝ) < C₂ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hC₂
    have hp1 := mul_le_mul h3 h6 (by norm_num : (0 : ℝ) ≤ 1) hC1p.le
    have hp2 := mul_le_mul h5 h4 (by norm_num : (0 : ℝ) ≤ 1) hC2p.le
    have hratio1 : (g₁ P / g₂ P) ^ 2 ≤ C₁ * C₂ := by
      rw [div_pow, div_le_iff₀ (pow_pos hg2 2)]
      have hc : g₁ P ^ 2 * max 1 (v₁.abs (x P)) ≤ (C₁ * C₂ * g₂ P ^ 2) * max 1 (v₁.abs (x P)) := by
        linarith [hp1]
      have hc' := (mul_le_mul_iff_of_pos_right hM0).mp hc
      linarith [hc']
    have hratio2 : (g₂ P / g₁ P) ^ 2 ≤ C₁ * C₂ := by
      rw [div_pow, div_le_iff₀ (pow_pos hg1 2)]
      have hc : g₂ P ^ 2 * max 1 (v₁.abs (x P)) ≤ (C₂ * C₁ * g₁ P ^ 2) * max 1 (v₁.abs (x P)) := by
        linarith [hp2]
      have hc' := (mul_le_mul_iff_of_pos_right hM0).mp hc
      linarith [hc']
    have hde : d P = Real.log (g₁ P) - Real.log (g₂ P) := rfl
    rw [hde, ← Real.log_div (ne_of_gt hg1) (ne_of_gt hg2), abs_le]
    constructor
    · have hlog2 := Real.log_le_log (pow_pos (div_pos hg2 hg1) 2) hratio2
      rw [Real.log_pow, Real.log_mul (ne_of_gt hC1p) (ne_of_gt hC2p)] at hlog2
      norm_num at hlog2
      have hinv : g₂ P / g₁ P = (g₁ P / g₂ P)⁻¹ := (inv_div _ _).symm
      rw [hinv, Real.log_inv] at hlog2
      linarith [hlog2]
    · have hlog1 := Real.log_le_log (pow_pos (div_pos hg1 hg2) 2) hratio1
      rw [Real.log_pow, Real.log_mul (ne_of_gt hC1p) (ne_of_gt hC2p)] at hlog1
      norm_num at hlog1
      linarith [hlog1]
  have hdouble (P : H) : d ((2 : ℕ) • P) = 4 * d P := by
    by_cases hP : P = 0
    · subst hP
      have h2z : ((2 : ℕ) • (0 : H)) = (0 : H) := by simp
      have hde0 : d (0 : H) = Real.log (g₁ 0) - Real.log (g₂ 0) := rfl
      rw [h2z, hde0, hg₁0, hg₂0]
      simp
    · by_cases h2P : (2 : ℕ) • P = 0
      · obtain ⟨ht1, ht2⟩ := htriv P hP h2P
        rw [(habs P).2.2] at ht1
        have hg1 := (hgb P).1
        have hg2 := (hgb P).2.1
        have hVne : v₂.abs (3 * x P ^ 2 + (E.a : K)) ≠ 0 := by
          intro hV0
          rw [hV0, zero_mul] at ht1
          norm_num at ht1
        have hp4 : g₁ P ^ 4 = g₂ P ^ 4 :=
          mul_left_cancel₀ hVne (ht1.trans ht2.symm)
        have hgeq : g₁ P = g₂ P :=
          (pow_left_inj₀ hg1.le hg2.le (by norm_num : (4 : ℕ) ≠ 0)).mp hp4
        have hde : d P = Real.log (g₁ P) - Real.log (g₂ P) := rfl
        have hde0 : d (0 : H) = Real.log (g₁ 0) - Real.log (g₂ 0) := rfl
        have h0 : d (0 : H) = 0 := by
          rw [hde0, hg₁0, hg₂0]
          simp
        have hdp : d P = 0 := by
          rw [hde, hgeq, sub_self]
        rw [h2P, h0, hdp, mul_zero]
      · obtain ⟨hdu1, hdu2⟩ := hdupl P hP h2P
        rw [← (habs P).2.1] at hdu2
        have hg1 := (hgb P).1
        have hg2 := (hgb P).2.1
        have hg1u := (hgb ((2 : ℕ) • P)).1
        have hApos : (0 : ℝ) < v₁.abs (2 * y P) := by
          have hprod : 0 < v₁.abs (2 * y P) * g₁ P ^ 4 := by
            rw [← hdu1]
            exact hg1u
          have h4p : (0 : ℝ) < g₁ P ^ 4 := pow_pos hg1 4
          by_contra hAne
          have hAle : v₁.abs (2 * y P) ≤ 0 := le_of_not_gt hAne
          have hmul := mul_le_mul_of_nonneg_right hAle h4p.le
          linarith [hprod, hmul]
        have hd2 : d ((2 : ℕ) • P) =
            Real.log (g₁ ((2 : ℕ) • P)) - Real.log (g₂ ((2 : ℕ) • P)) := rfl
        have hdP : d P = Real.log (g₁ P) - Real.log (g₂ P) := rfl
        rw [hd2, hdP, hdu1, hdu2,
          Real.log_mul (ne_of_gt hApos) (ne_of_gt (pow_pos hg1 4)),
          Real.log_mul (ne_of_gt hApos) (ne_of_gt (pow_pos hg2 4)),
          Real.log_pow, Real.log_pow]
        ring
  have hiter (n : ℕ) (P : H) : d ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * d P := by
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hs : ((2 : ℕ) ^ (n + 1)) • P = (2 : ℕ) • (((2 : ℕ) ^ n) • P) := by
        rw [pow_succ', mul_nsmul']
      rw [hs, hdouble, ih]
      ring
  refine ⟨hbnd, hdouble, hiter, ?_⟩
  funext P
  have hd0 : d P = 0 := by
    by_contra hne
    have habs_pos : (0 : ℝ) < |d P| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      ((Real.log C₁ + Real.log C₂) / 2 / |d P|) (by norm_num : (1 : ℝ) < 4)
    have hb := hbnd ((2 ^ n : ℕ) • P)
    rw [hiter n P, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4) n)] at hb
    have hlt : (Real.log C₁ + Real.log C₂) / 2 < (4 : ℝ) ^ n * |d P| :=
      (div_lt_iff₀ habs_pos).mp hn
    linarith [hb, hlt]
  have hlog : Real.log (g₁ P) = Real.log (g₂ P) := by
    have hde : d P = Real.log (g₁ P) - Real.log (g₂ P) := rfl
    rw [hde] at hd0
    linarith [hd0]
  calc g₁ P = Real.exp (Real.log (g₁ P)) := (Real.exp_log (hgb P).1).symm
    _ = Real.exp (Real.log (g₂ P)) := by rw [hlog]
    _ = g₂ P := Real.exp_log (hgb P).2.1
