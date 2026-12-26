import Mathlib

theorem Conjectures.GeneralizedRamanujan.TranslationRecurrence : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : V ≃ₗ[ℂ] V), let n := Module.finrank ℂ V; ∃ a : ℕ → ℂ, a n=1 ∧ a 0 ≠ 0 ∧ ∀ (v : V) (f : Module.Dual ℂ V) (k : ℤ), (∑ j ∈ Finset.range (n+1), a j*f ((T^(k+j)) v))=0) := by
  classical
  intro V _ _ _ T n
  let p := T.toLinearMap.charpoly
  have hdeg : p.natDegree = n := LinearMap.charpoly_natDegree T.toLinearMap
  have hmonic : p.Monic := LinearMap.charpoly_monic T.toLinearMap
  refine ⟨fun j => p.coeff j, ?_, ?_, ?_⟩
  · rw [← hdeg]
    exact hmonic.leadingCoeff
  · dsimp only
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hdet : T.toLinearMap.det ≠ 0 := by
      have h : T.toLinearMap.det * T.symm.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp, LinearEquiv.comp_coe, T.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.det_id]
      exact left_ne_zero_of_mul_eq_one h
    have hev : p.eval 0 = (-1 : ℂ) ^ n * T.toLinearMap.det := by
      let b := Module.finBasis ℂ V
      let M := LinearMap.toMatrix b b T.toLinearMap
      rw [← LinearMap.det_toMatrix b T.toLinearMap]
      have hp : p = M.charpoly := (LinearMap.charpoly_toMatrix T.toLinearMap b).symm
      rw [hp]
      change (Polynomial.evalRingHom 0) M.charpoly = (-1 : ℂ) ^ n * M.det
      rw [Matrix.charpoly, RingHom.map_det]
      have hmat : (Polynomial.evalRingHom 0).mapMatrix (Matrix.charmatrix M) = -M := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [hmat, Matrix.det_neg, Fintype.card_fin]
    rw [hev]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdet
  · intro v f k
    have hch : Polynomial.aeval T.toLinearMap p = 0 :=
      LinearMap.aeval_self_charpoly T.toLinearMap
    have hsum : (∑ j ∈ Finset.range (n + 1), p.coeff j • (T.toLinearMap ^ j)) = 0 := by
      rw [Polynomial.aeval_eq_sum_range, hdeg] at hch
      exact hch
    have happ := congr_arg (fun L : V →ₗ[ℂ] V => f (L ((T ^ k) v))) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      map_sum, map_smul, map_zero, smul_eq_mul] at happ
    have hpow : ∀ j : ℕ, (T.toLinearMap ^ j) ((T ^ k) v) = (T ^ (k + j)) v := by
      intro j
      rw [add_comm k (j : ℤ), zpow_add, zpow_natCast]
      have hcoe : ∀ m : ℕ, (T.toLinearMap ^ m) = (T ^ m).toLinearMap := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          ext x
          rw [pow_succ', pow_succ']
          change T.toLinearMap ((T.toLinearMap ^ m) x) = T ((T ^ m) x)
          rw [ih]
          rfl
      rw [hcoe j]
      rfl
    convert happ using 2 with j _
    rw [hpow j]
