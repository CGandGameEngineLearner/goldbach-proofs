import Mathlib

theorem Conjectures.LanglandsBridges.InertHermitianUnitPivot : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (σ : R ≃+* R)
      (A : Matrix (Fin 2) (Fin 2) R),
      Function.Involutive σ → (∃ t : R, t + σ t = 1) →
      (A.map σ).transpose = A → (∃ i j, IsUnit (A i j)) →
      ∃ P : (Matrix (Fin 2) (Fin 2) R)ˣ, ∃ a b : R,
        IsUnit a ∧ σ a = a ∧ σ b = b ∧ Associated b A.det ∧
        (P.val.map σ).transpose * A * P.val = !![a,0;0,b]) := by
  classical
  intro R _ _ σ A hσ ht hA hu
  obtain ⟨t, ht⟩ := ht
  let dag := fun M : Matrix (Fin 2) (Fin 2) R => (M.map σ).transpose
  have hm (M N) : dag (M * N) = dag N * dag M := by
    simp only [dag, Matrix.map_mul, Matrix.transpose_mul]
  have hinv (M) : dag (dag M) = M := by
    ext i j
    exact hσ _
  have hpiv : ∃ P : Matrix (Fin 2) (Fin 2) R, IsUnit P ∧ IsUnit ((dag P * A * P) 0 0) := by
    by_cases h0 : IsUnit (A 0 0)
    · refine ⟨!![1,0;0,1], ?_, ?_⟩
      · simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      · simpa [dag, Matrix.mul_apply, Fin.sum_univ_two] using h0
    by_cases h1 : IsUnit (A 1 1)
    · refine ⟨!![0,1;1,0], ?_, ?_⟩
      · simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      · simpa [dag, Matrix.mul_apply, Fin.sum_univ_two] using h1
    have h10 : σ (A 1 0) = A 0 1 := congrArg (fun M => M 0 1) hA
    have h01 : σ (A 0 1) = A 1 0 := congrArg (fun M => M 1 0) hA
    have hu' : IsUnit (A 0 1) := by
      obtain ⟨i,j,h⟩ := hu
      fin_cases i <;> fin_cases j
      · exact (h0 h).elim
      · exact h
      · rw [← h10]
        exact h.map σ
      · exact (h1 h).elim
    obtain ⟨u, hu⟩ := hu'
    let z := (↑u⁻¹ : R) * t
    have hz : A 0 1 * z = t := by simp [z, ← hu, ← mul_assoc]
    have hz' : A 1 0 * σ z = σ t := by rw [← h01, ← map_mul, hz]
    refine ⟨!![1,0;z,1], ?_, ?_⟩
    · simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    · have e : (dag !![1,0;z,1] * A * !![1,0;z,1]) 0 0 =
          1 - (-(A 0 0 + A 1 1 * (z * σ z))) := by
        simp [dag, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hz + hz' + ht
      rw [e]
      apply IsLocalRing.isUnit_or_isUnit_one_sub_self _ |>.resolve_left
      intro h
      have hh : IsUnit (A 0 0 + A 1 1 * (z * σ z)) := by simpa using h.neg
      have h' := IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh
      exact h1 (isUnit_of_mul_isUnit_left (h'.resolve_left h0))
  obtain ⟨P,hP,h⟩ := hpiv
  let B := dag P * A * P
  have hB : dag B = B := by
    change dag A = A at hA
    simp only [B, hm, hinv, hA, mul_assoc]
  change IsUnit (B 0 0) at h
  let z := -(↑h.unit⁻¹ : R) * B 0 1
  let Q : Matrix (Fin 2) (Fin 2) R := !![1,z;0,1]
  have hQ : IsUnit Q := by simp [Q, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  let C := dag Q * B * Q
  have hC : dag C = C := by simp only [C, hm, hinv, hB, mul_assoc]
  have h00 : C 0 0 = B 0 0 := by simp [C, Q, dag, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : C 0 1 = 0 := by
    have hmul : B 0 0 * (↑h.unit⁻¹ : R) = 1 := h.unit.mul_inv
    simp [C, Q, dag, Matrix.mul_apply, Fin.sum_univ_two, z, ← mul_assoc, hmul]
  have h10 : C 1 0 = 0 := by
    have hh : σ (C 0 1) = C 1 0 := congrArg (fun M => M 1 0) hC
    rw [← hh, h01, map_zero]
  let U := (hP.mul hQ).unit
  have he : dag U.val * A * U.val = C := by
    change dag (P * Q) * A * (P * Q) = C
    simp only [C,B,hm,mul_assoc]
  have ha : IsUnit (C 0 0) := h00.symm ▸ h
  refine ⟨U, C 0 0, C 1 1, ha, congrArg (fun M => M 0 0) hC, congrArg (fun M => M 1 1) hC, ?_, ?_⟩
  · have hdu : IsUnit (dag U.val).det := by
      apply isUnit_of_mul_isUnit_left (y := (dag (↑U⁻¹)).det)
      rw [← Matrix.det_mul, ← hm, Units.inv_mul]
      simp [dag]
    have hdet := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_mul] at hdet
    have hdiag : C.det = C 0 0 * C 1 1 := by simp [Matrix.det_fin_two, h01]
    refine (associated_unit_mul_right _ _ ha).trans ?_
    rw [← hdiag, ← hdet]
    exact (associated_mul_unit_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)).trans
      (associated_unit_mul_left _ _ hdu)
  · change dag U.val * A * U.val = _
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

