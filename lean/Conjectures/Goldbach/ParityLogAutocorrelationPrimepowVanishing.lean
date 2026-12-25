import Mathlib

theorem Conjectures.Goldbach.ParityLogAutocorrelationPrimepowVanishing : (by
  classical
  exact ∀ (β : ℝ), (1 : ℝ) / 3 < β →
    ((∀ (φ : ℝ → ℝ), Continuous φ →
      (∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ β ≤ u) → φ u = 0) →
      (let F (v : ℝ) : ℝ := φ (Real.exp v) * Real.exp (v / 2);
       let R (w : ℝ) : ℝ := ∫ v : ℝ, F (v + w) * F v;
       R 0 = (∫ u in Set.Ioi (0 : ℝ), (φ u) ^ 2) ∧
       ∀ p m : ℕ, Nat.Prime p → 1 ≤ m →
         R (Real.log ((p ^ m : ℕ) : ℝ)) = 0 ∧
         R (-Real.log ((p ^ m : ℕ) : ℝ)) = 0)) ↔ β ≤ (2 : ℝ) / 3)) := by
  classical
  intro β hβ
  constructor
  · intro h
    by_contra hgt
    have hβ_gt : (2 : ℝ) / 3 < β := lt_of_not_ge hgt
    let φ : ℝ → ℝ := fun u => max 0 (min (u - (1 : ℝ) / 3) (β - u))
    have hφ_cont : Continuous φ :=
      continuous_const.max ((continuous_id.sub continuous_const).min
        (continuous_const.sub continuous_id))
    have hφ_supp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ β ≤ u) → φ u = 0 := by
      intro u hu
      rcases hu with h1 | h2
      · refine max_eq_left (le_trans (min_le_left _ _) ?_)
        linarith
      · refine max_eq_left (le_trans (min_le_right _ _) ?_)
        linarith
    have hφ_nonneg : ∀ u : ℝ, 0 ≤ φ u := fun u => le_max_left 0 _
    have hφ_pos : ∀ u : ℝ, (1 : ℝ) / 3 < u → u < β → 0 < φ u := by
      intro u h1 h2
      exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right 0 _)
    have hR0 := ((h φ hφ_cont hφ_supp).2 2 1 Nat.prime_two le_rfl).1
    dsimp only at hR0
    have hlog2 : Real.log (((2 ^ 1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
    rw [hlog2] at hR0
    let F : ℝ → ℝ := fun v => φ (Real.exp v) * Real.exp (v / 2)
    let g : ℝ → ℝ := fun v => F (v + Real.log 2) * F v
    have hF_cont : Continuous F :=
      (hφ_cont.comp Real.continuous_exp).mul
        (Real.continuous_exp.comp (continuous_id.div_const 2))
    have hg_cont : Continuous g :=
      (hF_cont.comp (continuous_id.add continuous_const)).mul hF_cont
    have hg_nonneg : 0 ≤ g := by
      intro v
      exact mul_nonneg (mul_nonneg (hφ_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (hφ_nonneg _) (Real.exp_pos _).le)
    have hβ_pos : 0 < β := by linarith
    have hg_csupp : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := Real.log ((1 : ℝ) / 3)) (b := Real.log β)) ?_
      intro v hv
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      apply hv
      have hzero : φ (Real.exp v) = 0 := by
        rcases hnot with hlt | hgt'
        · refine hφ_supp (Real.exp v) (Or.inl ?_)
          have hexp_lt : Real.exp v < Real.exp (Real.log ((1 : ℝ) / 3)) :=
            Real.exp_lt_exp.mpr hlt
          rw [Real.exp_log (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)] at hexp_lt
          exact hexp_lt.le
        · refine hφ_supp (Real.exp v) (Or.inr ?_)
          have hexp_gt : Real.exp (Real.log β) < Real.exp v :=
            Real.exp_lt_exp.mpr hgt'
          rw [Real.exp_log hβ_pos] at hexp_gt
          exact hexp_gt.le
      simp only [g, F, hzero, zero_mul, mul_zero]
    have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
      hg_cont.integrable_of_hasCompactSupport hg_csupp
    let u0 : ℝ := ((1 : ℝ) / 3 + β / 2) / 2
    let v0 : ℝ := Real.log u0
    have hu0_gt : (1 : ℝ) / 3 < u0 := by dsimp [u0]; linarith
    have hu0_lt : u0 < β / 2 := by dsimp [u0]; linarith
    have hu0_pos : 0 < u0 := by linarith
    have hgv0_pos : 0 < g v0 := by
      have hexp0 : Real.exp v0 = u0 := Real.exp_log hu0_pos
      have hexp1 : Real.exp (v0 + Real.log 2) = 2 * u0 := by
        rw [Real.exp_add, hexp0, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      have h1 : 0 < φ (Real.exp v0) := by
        rw [hexp0]
        exact hφ_pos u0 hu0_gt (by linarith)
      have h2 : 0 < φ (Real.exp (v0 + Real.log 2)) := by
        rw [hexp1]
        exact hφ_pos (2 * u0) (by linarith) (by linarith)
      exact mul_pos (mul_pos h2 (Real.exp_pos _)) (mul_pos h1 (Real.exp_pos _))
    have hsupp_pos : 0 < MeasureTheory.volume (Function.support g) := by
      have hopen : IsOpen (Function.support g) := hg_cont.isOpen_support
      have hne : (Function.support g).Nonempty := ⟨v0, hgv0_pos.ne'⟩
      exact hopen.measure_pos MeasureTheory.volume hne
    have hpos : 0 < ∫ v : ℝ, g v :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hsupp_pos
    change ∫ v : ℝ, g v = 0 at hR0
    linarith
  · intro hβ_le φ _ hφ_supp
    dsimp only
    constructor
    · have hrew : (fun v : ℝ =>
          (φ (Real.exp v) * Real.exp (v / 2)) * (φ (Real.exp v) * Real.exp (v / 2))) =
          (fun v : ℝ => Real.exp v • (φ (Real.exp v)) ^ 2) := by
        ext v
        simp only [smul_eq_mul]
        have hexp : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (φ (Real.exp v) * Real.exp (v / 2)) * (φ (Real.exp v) * Real.exp (v / 2))
              = (Real.exp (v / 2) * Real.exp (v / 2)) * (φ (Real.exp v)) ^ 2 := by ring
          _ = Real.exp v * (φ (Real.exp v)) ^ 2 := by rw [hexp]
      simp only [add_zero]
      rw [hrew]
      exact MeasureTheory.integral_comp_exp (fun u => (φ u) ^ 2)
    · intro p m hp hm
      have hpm_ge2 : (2 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpow : 2 ≤ p ^ m := by
          calc
            2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
        exact_mod_cast hpow
      have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by linarith
      constructor
      · have hzero : ∀ v : ℝ,
            (φ (Real.exp (v + Real.log ((p ^ m : ℕ) : ℝ))) *
              Real.exp ((v + Real.log ((p ^ m : ℕ) : ℝ)) / 2)) *
            (φ (Real.exp v) * Real.exp (v / 2)) = 0 := by
          intro v
          by_cases hv : Real.exp v ≤ (1 : ℝ) / 3
          · rw [hφ_supp (Real.exp v) (Or.inl hv), zero_mul, mul_zero]
          · have hv_gt : (1 : ℝ) / 3 < Real.exp v := lt_of_not_ge hv
            have hshift : Real.exp (v + Real.log ((p ^ m : ℕ) : ℝ)) =
                ((p ^ m : ℕ) : ℝ) * Real.exp v := by
              rw [Real.exp_add, Real.exp_log hpm_pos, mul_comm]
            have hge : β ≤ Real.exp (v + Real.log ((p ^ m : ℕ) : ℝ)) := by
              rw [hshift]
              have h1 : 2 * Real.exp v ≤ ((p ^ m : ℕ) : ℝ) * Real.exp v :=
                mul_le_mul_of_nonneg_right hpm_ge2 (Real.exp_pos v).le
              linarith
            rw [hφ_supp _ (Or.inr hge), zero_mul, zero_mul]
        simp_rw [hzero]
        exact MeasureTheory.integral_zero ℝ ℝ
      · have hzero : ∀ v : ℝ,
            (φ (Real.exp (v + -Real.log ((p ^ m : ℕ) : ℝ))) *
              Real.exp ((v + -Real.log ((p ^ m : ℕ) : ℝ)) / 2)) *
            (φ (Real.exp v) * Real.exp (v / 2)) = 0 := by
          intro v
          by_cases hv : β ≤ Real.exp v
          · rw [hφ_supp (Real.exp v) (Or.inr hv), zero_mul, mul_zero]
          · have hv_lt : Real.exp v < β := lt_of_not_ge hv
            have hshift : Real.exp (v + -Real.log ((p ^ m : ℕ) : ℝ)) =
                Real.exp v / ((p ^ m : ℕ) : ℝ) := by
              rw [Real.exp_add, Real.exp_neg, Real.exp_log hpm_pos, div_eq_mul_inv]
            have hle : Real.exp (v + -Real.log ((p ^ m : ℕ) : ℝ)) ≤ (1 : ℝ) / 3 := by
              rw [hshift]
              rw [div_le_iff₀ hpm_pos]
              linarith
            rw [hφ_supp _ (Or.inl hle), zero_mul, zero_mul]
        simp_rw [hzero]
        exact MeasureTheory.integral_zero ℝ ℝ
