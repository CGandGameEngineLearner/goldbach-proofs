import Mathlib

theorem Conjectures.LanglandsBridges.UnitaryIntegralDeterminantSection : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (σ : R ≃+* R)
      (n : ℕ) (z : R), Function.Involutive σ → (∃ b : R, IsUnit (b - σ b)) →
      z * σ z = 1 →
      let J := Matrix.of fun i j : Fin (n+2) => if i.val + j.val = n+1 then (1 : R) else 0
      ∃ u v : R, IsUnit u ∧ u = z * σ u ∧ v * σ u = 1 ∧
        let D := Matrix.diagonal (fun i : Fin (n+2) =>
          if i.val = 0 then u else if i.val = n+1 then v else (1 : R))
        D.det = z ∧ (D.map σ).transpose * J * D = J) := by
  classical
  intro R _ _ σ n z hσ hb hz J
  obtain ⟨b, hb⟩ := hb
  have hu : ∃ u : R, IsUnit u ∧ u = z * σ u := by
    by_cases h1 : IsUnit (1 + z)
    · refine ⟨1 + z, h1, ?_⟩
      rw [map_add, map_one]; linear_combination -hz
    · refine ⟨b + z * σ b, ?_, ?_⟩
      · by_contra h
        have h2 : b + z * σ b ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr h
        have h3 : 1 + z ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr h1
        have h4 := Ideal.sub_mem _ h2 (Ideal.mul_mem_right (σ b) _ h3)
        have e : b + z * σ b - (1 + z) * σ b = b - σ b := by ring
        rw [e] at h4
        exact (IsLocalRing.mem_maximalIdeal _).mp h4 hb
      · rw [map_add, map_mul, hσ b]; linear_combination (-b) * hz
  obtain ⟨u, hu, huz⟩ := hu
  obtain ⟨v, hv⟩ := (hu.map σ).exists_left_inv
  refine ⟨u, v, hu, huz, hv, ?_⟩
  intro D
  have hv' : σ v * u = 1 := by
    have h := congrArg σ hv
    rwa [map_mul, hσ u, map_one] at h
  constructor
  · change (Matrix.diagonal _).det = z
    rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_castSucc, Finset.prod_eq_one]
    · rw [if_pos (by simp), if_neg (by simp), if_pos (by simp), one_mul]
      linear_combination v * huz + z * hv
    · intro i _
      have := i.isLt
      rw [if_neg (by simp), if_neg (by simp; omega)]
  · change ((Matrix.diagonal _).map σ).transpose * J * Matrix.diagonal _ = J
    rw [Matrix.diagonal_map (map_zero σ), Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change _ * (if i.val + j.val = n+1 then (1 : R) else 0) * _ = (if i.val + j.val = n+1 then (1 : R) else 0)
    have hi := i.isLt
    have hj := j.isLt
    by_cases h : i.val + j.val = n+1
    · rw [if_pos h, mul_one]
      by_cases h0 : i.val = 0
      · have h5 : j.val ≠ 0 := by omega
        have h6 : j.val = n+1 := by omega
        rw [if_pos h0, if_neg h5, if_pos h6, mul_comm]; exact hv
      · by_cases h7 : i.val = n+1
        · have h8 : j.val = 0 := by omega
          rw [if_neg h0, if_pos h7, if_pos h8]; exact hv'
        · have h8 : j.val ≠ 0 := by omega
          have h9 : j.val ≠ n+1 := by omega
          rw [if_neg h0, if_neg h7, if_neg h8, if_neg h9, map_one, mul_one]
    · rw [if_neg h, mul_zero, zero_mul]
