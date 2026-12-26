import Mathlib

theorem Conjectures.MolsTen.EquiangularLinesAbsoluteBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (α : ℝ), 0 ≤ α → α < 1 → (∀ i : Fin m, ∑ t : Fin n, x i t ^ 2 = 1) → (∀ i j : Fin m, i ≠ j → |∑ t : Fin n, x i t * x j t| = α) → m ≤ n * n := by
  intro n m x α hα0 hα1 hx hpair
  classical
  set M : Fin m → Fin n → Fin n → ℝ := fun i t s => x i t * x i s with hM
  have hinner_sq : ∀ i j : Fin m,
      (∑ t : Fin n, x i t * x j t) ^ 2 = if i = j then 1 else α ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [if_pos rfl]
      have h : ∑ t : Fin n, x i t * x i t = 1 := by
        rw [Finset.sum_congr rfl (g := fun t => x i t ^ 2)
          (fun t _ => by ring)]
        exact hx i
      rw [h]
      norm_num
    · simp only [if_neg hij]
      rw [← sq_abs, hpair i j hij]
  have hli : LinearIndependent ℝ M := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    set G := ∑ i ∈ s, g i with hG
    have heq : ∀ j ∈ s, (1 - α ^ 2) * g j + α ^ 2 * G = 0 := by
      intro j hj
      have h0 : ∑ t : Fin n, ∑ u : Fin n,
          (x j t * x j u) * (∑ i ∈ s, g i * (x i t * x i u)) = 0 := by
        have hpoint : ∀ t u : Fin n,
            ∑ i ∈ s, g i * (x i t * x i u) = 0 := by
          intro t u
          have h := congrFun (congrFun hg t) u
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM,
            Pi.zero_apply] at h
          exact h
        simp [hpoint]
      have h1 : ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 = 0 := by
        have step : ∑ t : Fin n, ∑ u : Fin n,
              (x j t * x j u) * (∑ i ∈ s, g i * (x i t * x i u))
            = ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 := by
          rw [Finset.sum_congr rfl (g := fun t => ∑ u : Fin n,
            ∑ i ∈ s, (x j t * x j u) * (g i * (x i t * x i u)))
            (fun t _ => Finset.sum_congr rfl
              (fun u _ => Finset.mul_sum s _ _))]
          calc ∑ t : Fin n, ∑ u : Fin n, ∑ i ∈ s,
                (x j t * x j u) * (g i * (x i t * x i u))
              = ∑ t : Fin n, ∑ i ∈ s, ∑ u : Fin n,
                (x j t * x j u) * (g i * (x i t * x i u)) := by
                apply Finset.sum_congr rfl
                intro t _
                exact Finset.sum_comm
            _ = ∑ i ∈ s, ∑ t : Fin n, ∑ u : Fin n,
                (x j t * x j u) * (g i * (x i t * x i u)) :=
                Finset.sum_comm
            _ = ∑ i ∈ s, g i * (∑ t : Fin n, x j t * x i t) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                ring
        rw [step] at h0
        exact h0
      have h2 : ∑ i ∈ s, g i * (if j = i then 1 else α ^ 2) = 0 := by
        rw [← h1]
        apply Finset.sum_congr rfl
        intro i _
        rw [hinner_sq j i]
      have h3 : (∑ i ∈ s, g i * (if j = i then 1 else α ^ 2))
          = g j + α ^ 2 * (G - g j) := by
        have hsplit : g j + ∑ i ∈ s.erase j,
              g i * (if j = i then (1 : ℝ) else α ^ 2)
            = ∑ i ∈ s, g i * (if j = i then (1 : ℝ) else α ^ 2) := by
          have h := Finset.add_sum_erase s
            (fun i => g i * (if j = i then (1 : ℝ) else α ^ 2)) hj
          simpa using h
        have hdiff : ∑ i ∈ s.erase j, g i * (if j = i then (1 : ℝ) else α ^ 2)
            = α ^ 2 * ∑ i ∈ s.erase j, g i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_erase] at hi
          rw [if_neg (Ne.symm hi.1)]
          ring
        have hG' : G = g j + ∑ i ∈ s.erase j, g i := by
          rw [hG]
          exact (Finset.add_sum_erase s g hj).symm
        calc (∑ i ∈ s, g i * (if j = i then (1 : ℝ) else α ^ 2))
            = g j + ∑ i ∈ s.erase j,
              g i * (if j = i then (1 : ℝ) else α ^ 2) := hsplit.symm
          _ = g j + α ^ 2 * (G - g j) := by
              rw [hdiff, hG']
              ring
      rw [h3] at h2
      linarith [h2]
    have hG0 : G = 0 := by
      have hsum : ∑ j ∈ s, ((1 - α ^ 2) * g j + α ^ 2 * G) = 0 := by
        rw [Finset.sum_congr rfl heq]
        simp
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul] at hsum
      have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨j, hj⟩
      have hcoeff : (1 - α ^ 2) + s.card * α ^ 2 ≠ 0 := by
        have hαsq : α ^ 2 < 1 := by nlinarith [hα0, hα1]
        have hcard' : (1 : ℝ) ≤ s.card := by exact_mod_cast hcard
        have hnn : (0 : ℝ) ≤ α ^ 2 := sq_nonneg α
        nlinarith [mul_le_mul_of_nonneg_right hcard' hnn]
      have : ((1 - α ^ 2) + s.card * α ^ 2) * G = 0 := by
        rw [hG] at hsum ⊢
        linarith [hsum]
      exact (mul_eq_zero.mp this).resolve_left hcoeff
    have hj0 := heq j hj
    simp [hG0] at hj0
    have hαsq : α ^ 2 < 1 := by nlinarith [hα0, hα1]
    exact hj0.resolve_left (by linarith [hαsq])
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  refine le_trans hle ?_
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Nat.mul_comm]
