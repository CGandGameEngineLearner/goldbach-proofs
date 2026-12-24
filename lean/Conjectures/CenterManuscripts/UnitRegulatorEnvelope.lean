import Mathlib

open NumberField IsDedekindDomain
set_option maxHeartbeats 600000 in
theorem Conjectures.CenterManuscripts.UnitRegulatorEnvelope : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); let major := fun (K : Type) [Field K] [NumberField K] (r : ℕ) => 0 < r ∧ (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K ≤ r; ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), ∀ r : ℕ, major K r → let s := Nat.card (NumberField.InfinitePlace K) + T.card; let p := max 1 (T.sup (fun v => N v)); s ≤ Module.finrank ℚ K + (∏ v ∈ T, N v) ∧ p ≤ (∏ v ∈ T, N v) ∧ 0 < R T ∧ R T ≤ ((r * (∏ v ∈ T, N v) : ℕ) : ℝ)) := by
  classical
  intro N R major K _ _ T r hr s p
  have hn (v : FinitePlace K) : 1 < N v := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hl (v : FinitePlace K) : 0 < Real.log (N v : ℝ) :=
    Real.log_pos (by exact_mod_cast hn v)
  have hprod : 2^T.card ≤ ∏ v ∈ T, N v := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun v _ => hn v)
  have hc : T.card < ∏ v ∈ T, N v := (Nat.lt_two_pow_self).trans_le hprod
  have hreg := Units.regulator_pos K
  refine ⟨Nat.add_le_add ?_ hc.le, max_le (by omega) ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  · exact Finset.sup_le fun v hv => Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem _ hv)
  · unfold R
    dsimp only
    exact mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hreg)
      (Finset.prod_pos (fun v _ => hl v))
  · have bound (G : Subgroup (ClassGroup (RingOfIntegers K))) :
        (Nat.card G : ℝ) * Units.regulator K ≤ r := by
      apply le_trans _ hr.2
      apply mul_le_mul_of_nonneg_right _ hreg.le
      apply Nat.cast_le.mpr
      have h := Nat.card_le_card_of_injective (fun x : G => x.val) Subtype.val_injective
      rwa [Nat.card_eq_fintype_card (α := ClassGroup (RingOfIntegers K))] at h
    rw [Nat.cast_mul,Nat.cast_prod]
    apply mul_le_mul (bound _)
    · exact Finset.prod_le_prod₀ (fun v _ => (hl v).le)
        (fun v _ => (Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < N v by have := hn v; omega))).trans
          (by linarith))
    · exact (Finset.prod_pos (fun v _ => hl v)).le
    · positivity
