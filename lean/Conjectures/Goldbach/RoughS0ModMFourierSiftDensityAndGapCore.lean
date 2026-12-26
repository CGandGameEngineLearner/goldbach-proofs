import Mathlib

theorem Conjectures.Goldbach.RoughS0ModMFourierSiftDensityAndGapCore : (by
  classical
  exact
    (∀ (m a r : ℕ), 1 ≤ m →
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℝ))
      (1 / (m : ℂ)) * (∑ j ∈ Finset.range m, ζ ^ (j * a) * star (ζ ^ (j * r))) =
        if a % m = r % m then 1 else 0) ∧
    (∀ (M : ℕ) (S : Finset ℕ),
      2 ∣ M → (∀ p ∈ S, p.Prime ∧ 2 < p) →
      (∏ p ∈ S.filter (fun p => ¬ p ∣ M), (1 - 1 / ((p : ℝ) - 1))) =
        (2 * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        ((1 / 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ)))) ∧
    (∀ (m j : ℕ), 2 ≤ m → 1 ≤ j → j < m →
      (1 - Real.cos (2 * Real.pi / (m : ℝ)) = 2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2) ∧
      (0 < 1 - Real.cos (2 * Real.pi / (m : ℝ))) ∧
      (1 - Real.cos (2 * Real.pi / (m : ℝ)) ≤ 1 - Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m a r hm
    dsimp only
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℝ))
    let w : ℂ := Complex.exp ((((a : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℝ)))
    have hm_ne_r : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hterm : ∀ j : ℕ, ζ ^ (j * a) * star (ζ ^ (j * r)) = w ^ j := by
      intro j
      change ζ ^ (j * a) * (starRingEnd ℂ) (ζ ^ (j * r)) = w ^ j
      rw [show ζ ^ (j * a) = Complex.exp ((j * a : ℕ) * (2 * Real.pi * Complex.I / (m : ℝ))) by
            dsimp only [ζ]; rw [← Complex.exp_nat_mul],
          show ζ ^ (j * r) = Complex.exp ((j * r : ℕ) * (2 * Real.pi * Complex.I / (m : ℝ))) by
            dsimp only [ζ]; rw [← Complex.exp_nat_mul],
          ← Complex.exp_conj, ← Complex.exp_add]
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hsum_eq : ∑ j ∈ Finset.range m, ζ ^ (j * a) * star (ζ ^ (j * r)) = ∑ j ∈ Finset.range m, w ^ j :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    rw [hsum_eq]
    by_cases hmod : a % m = r % m
    · rw [if_pos hmod]
      have hdvd : (m : ℤ) ∣ ((a : ℤ) - (r : ℤ)) := by
        have h1 : (a : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by exact_mod_cast hmod
        refine ⟨(a : ℤ) / (m : ℤ) - (r : ℤ) / (m : ℤ), ?_⟩
        have ha := Int.mul_ediv_add_emod (a : ℤ) (m : ℤ)
        have hr := Int.mul_ediv_add_emod (r : ℤ) (m : ℤ)
        linarith
      rcases hdvd with ⟨k, hk⟩
      have hw1 : w = 1 := by
        dsimp only [w]
        rw [hk]
        push_cast
        have harg : (m : ℂ) * (k : ℂ) * (2 * ↑Real.pi * Complex.I / (m : ℂ)) =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          field_simp
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [hw1]
      simp [hm_ne_c]
    · rw [if_neg hmod]
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        rw [Complex.exp_eq_one_iff] at hw1
        rcases hw1 with ⟨k, hk⟩
        have h2piI_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hcancel : ((((a : ℤ) - (r : ℤ) : ℤ) : ℂ) / (m : ℂ)) = (k : ℂ) := by
          have h1 : ((((a : ℤ) - (r : ℤ) : ℤ) : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast at hk ⊢
            linear_combination hk
          exact mul_right_cancel₀ h2piI_ne h1
        have heq_c : (((a : ℤ) - (r : ℤ) : ℤ) : ℂ) = ((k * (m : ℤ) : ℤ) : ℂ) := by
          field_simp at hcancel
          push_cast at hcancel ⊢
          linear_combination hcancel
        have heq_z : (a : ℤ) - (r : ℤ) = k * (m : ℤ) := by exact_mod_cast heq_c
        have hmod_z : (a : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by
          have : (a : ℤ) = (r : ℤ) + (m : ℤ) * k := by linarith
          rw [this, Int.add_mul_emod_self_left]
        have hmod_n : a % m = r % m := by exact_mod_cast hmod_z
        exact hmod hmod_n
      have hwm : w ^ m = 1 := by
        dsimp only [w]
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) * ((((a : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℝ))) =
            ((((a : ℤ) - (r : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (r : ℤ))
      rw [geom_sum_eq hw_ne1, hwm]
      simp
  · intro M S _hM hS
    have hpair :
        (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ S, (1 - 1 / (p : ℝ))) =
          ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).2
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hsplit :
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) =
          (∏ p ∈ S.filter (fun p => p ∣ M), (1 - 1 / ((p : ℝ) - 1))) *
            (∏ p ∈ S.filter (fun p => ¬ p ∣ M), (1 - 1 / ((p : ℝ) - 1))) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ M) (fun p => 1 - 1 / ((p : ℝ) - 1))).symm
    have hcancel :
        (∏ p ∈ S.filter (fun p => p ∣ M), (1 - 1 / ((p : ℝ) - 1))) *
          (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun p hp => ?_)
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hpS).2
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    calc
      ∏ p ∈ S.filter (fun p => ¬ p ∣ M), (1 - 1 / ((p : ℝ) - 1))
          = 1 * ∏ p ∈ S.filter (fun p => ¬ p ∣ M), (1 - 1 / ((p : ℝ) - 1)) := by ring
      _ = ((∏ p ∈ S.filter (fun p => p ∣ M), (1 - 1 / ((p : ℝ) - 1))) *
            (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (∏ p ∈ S.filter (fun p => ¬ p ∣ M), (1 - 1 / ((p : ℝ) - 1))) := by rw [hcancel]
      _ = (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) *
            (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
            rw [hsplit]; ring
      _ = (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
            (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
            rw [← hpair]
      _ = (2 * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
            (∏ p ∈ S.filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            ((1 / 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))) := by ring
  · intro m j hm hj hjm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hid : 1 - Real.cos (2 * Real.pi / (m : ℝ)) = 2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 := by
      have harg : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
      rw [harg, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))]
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos hpi_pos hm_pos) ?_
      rw [div_lt_iff₀ hm_pos]
      nlinarith
    have hpos : 0 < 1 - Real.cos (2 * Real.pi / (m : ℝ)) := by
      rw [hid]
      positivity
    refine ⟨hid, hpos, ?_⟩
    have hcos_le : Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)) ≤ Real.cos (2 * Real.pi / (m : ℝ)) := by
      have hθ1_nn : 0 ≤ 2 * Real.pi / (m : ℝ) := by positivity
      by_cases h2j : 2 * j ≤ m
      · have h2j_r : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2j
        have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hθ1_le : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi * (j : ℝ) / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
          nlinarith
        have hθ2_le_pi : 2 * Real.pi * (j : ℝ) / (m : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hm_pos]
          nlinarith
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hθ1_nn, hθ1_le.trans hθ2_le_pi⟩ ⟨hθ1_nn.trans hθ1_le, hθ2_le_pi⟩ hθ1_le
      · let j' : ℕ := m - j
        have hj'_ge1 : (1 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast (show 1 ≤ j' by omega)
        have h2j'_le : 2 * (j' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * j' ≤ m by omega)
        have hflip : Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)) =
            Real.cos (2 * Real.pi * (j' : ℝ) / (m : ℝ)) := by
          have hj'_eq : (j' : ℝ) = (m : ℝ) - (j : ℝ) := by
            dsimp only [j']
            exact Nat.cast_sub (le_of_lt hjm)
          have harg : 2 * Real.pi * (j' : ℝ) / (m : ℝ) =
              2 * Real.pi - 2 * Real.pi * (j : ℝ) / (m : ℝ) := by
            rw [hj'_eq]
            field_simp
          rw [harg, Real.cos_two_pi_sub]
        rw [hflip]
        have hθ1_le : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi * (j' : ℝ) / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
          nlinarith
        have hθ2_le_pi : 2 * Real.pi * (j' : ℝ) / (m : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hm_pos]
          nlinarith
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hθ1_nn, hθ1_le.trans hθ2_le_pi⟩ ⟨hθ1_nn.trans hθ1_le, hθ2_le_pi⟩ hθ1_le
    linarith
