import Mathlib

theorem Conjectures.MolsTen.FisherGramBound : ∀ (v b : ℕ) (x : Fin b → Fin v → ℝ) (k lam : ℝ), 0 ≤ lam → lam < k → (∀ i : Fin b, ∑ t : Fin v, x i t * x i t = k) → (∀ i j : Fin b, i ≠ j → ∑ t : Fin v, x i t * x j t = lam) → b ≤ v := by
  intro v b x k lam hlam hlk hdiag hoff
  classical
  have hli : LinearIndependent ℝ x := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    -- dot the vanishing combination with x j
    have hcoord : ∀ t : Fin v, ∑ i ∈ s, g i * x i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdot : ∀ j' : Fin b,
        ∑ i ∈ s, g i * (∑ t : Fin v, x j' t * x i t) = 0 := by
      intro j'
      calc ∑ i ∈ s, g i * (∑ t : Fin v, x j' t * x i t)
          = ∑ i ∈ s, ∑ t : Fin v, x j' t * (g i * x i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin v, ∑ i ∈ s, x j' t * (g i * x i t) := Finset.sum_comm
        _ = ∑ t : Fin v, x j' t * (∑ i ∈ s, g i * x i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    set Sg := ∑ i ∈ s, g i with hSg
    have heq : ∀ j' ∈ s, lam * Sg + (k - lam) * g j' = 0 := by
      intro j' hj'
      have hterm : ∀ i ∈ s,
          g i * (∑ t : Fin v, x j' t * x i t)
            = lam * g i + (if i = j' then (k - lam) * g i else 0) := by
        intro i _
        by_cases hij : i = j'
        · subst hij
          rw [hdiag i]
          simp
          ring
        · rw [hoff j' i (Ne.symm hij)]
          simp [hij]
          ring
      have h := hdot j'
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq' s j' (fun i => (k - lam) * g i)] at h
      rw [if_pos hj'] at h
      rw [← hSg] at h
      exact h
    -- summing over j' forces Sg = 0
    have hsum_eq : (s.card : ℝ) * (lam * Sg) + (k - lam) * Sg = 0 := by
      have h : ∑ j' ∈ s, (lam * Sg + (k - lam) * g j') = 0 :=
        Finset.sum_eq_zero heq
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        ← hSg, nsmul_eq_mul] at h
      exact h
    have hcoeff : (0 : ℝ) < (k - lam) + s.card * lam := by
      have h1 : (0 : ℝ) < k - lam := by linarith
      have h2 : (0 : ℝ) ≤ s.card * lam :=
        mul_nonneg (Nat.cast_nonneg _) hlam
      linarith
    have hSg0 : Sg = 0 := by
      have hfact : Sg * ((k - lam) + s.card * lam) = 0 := by
        have h := hsum_eq
        ring_nf at h ⊢
        linarith [h]
      rcases mul_eq_zero.mp hfact with h | h
      · exact h
      · linarith [hcoeff]
    have hj_eq := heq j hj
    rw [hSg0, mul_zero, zero_add] at hj_eq
    rcases mul_eq_zero.mp hj_eq with h | h
    · linarith
    · exact h
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle
