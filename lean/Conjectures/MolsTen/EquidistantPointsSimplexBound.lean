import Mathlib

theorem Conjectures.MolsTen.EquidistantPointsSimplexBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (d : ℝ), 0 < d → (∀ i j : Fin m, i ≠ j → ∑ t : Fin n, (x i t - x j t) ^ 2 = d) → m ≤ n + 1 := by
  intro n m x d hd hpair
  rcases m with _ | m'
  · simp
  set v : Fin m' → Fin n → ℝ := fun i t => x i.succ t - x 0 t with hv
  have hnorm : ∀ i : Fin m', ∑ t : Fin n, v i t ^ 2 = d := by
    intro i
    have h := hpair i.succ 0 (Fin.succ_ne_zero i)
    exact h
  have hinner : ∀ i j : Fin m', ∑ t : Fin n, v i t * v j t = if i = j then d else d / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [← hnorm i]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · rw [if_neg hij]
      have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      have h := hpair i.succ j.succ hne
      have hexp : ∑ t : Fin n, (x i.succ t - x j.succ t) ^ 2
          = d + d - 2 * ∑ t : Fin n, v i t * v j t := by
        have hterm : ∀ t : Fin n, (x i.succ t - x j.succ t) ^ 2
            = v i t ^ 2 + v j t ^ 2 - 2 * (v i t * v j t) := by
          intro t
          simp only [hv]
          ring
        rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, hnorm i, hnorm j]
      rw [hexp] at h
      linarith [h]
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    set G := ∑ i ∈ s, g i with hG
    have heq : ∀ j ∈ s, g j + G = 0 := by
      intro j hj
      have h1 : ∑ i ∈ s, g i * (∑ t : Fin n, v j t * v i t) = 0 := by
        have hpoint : ∀ t : Fin n, ∑ i ∈ s, g i * v i t = 0 := by
          intro t
          have h := congrFun hg t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          exact h
        have h0 : ∑ t : Fin n, v j t * (∑ i ∈ s, g i * v i t) = 0 := by
          simp [hpoint]
        have hswap : ∑ t : Fin n, v j t * (∑ i ∈ s, g i * v i t)
            = ∑ i ∈ s, g i * (∑ t : Fin n, v j t * v i t) := by
          rw [Finset.sum_congr rfl (g := fun t => ∑ i ∈ s, v j t * (g i * v i t))
            (fun t _ => Finset.mul_sum s _ _)]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        rw [hswap] at h0
        exact h0
      have h2 : ∑ i ∈ s, g i * (if j = i then d else d / 2) = 0 := by
        rw [← h1]
        apply Finset.sum_congr rfl
        intro i _
        rw [hinner j i]
      have h3 : (∑ i ∈ s, g i * (if j = i then d else d / 2))
          = (d / 2) * (g j + G) := by
        have hsplit : g j * d + ∑ i ∈ s.erase j,
              g i * (if j = i then d else d / 2)
            = ∑ i ∈ s, g i * (if j = i then d else d / 2) := by
          have h := Finset.add_sum_erase s
            (fun i => g i * (if j = i then d else d / 2)) hj
          simpa using h
        have hdiff : ∑ i ∈ s.erase j, g i * (if j = i then d else d / 2)
            = (d / 2) * ∑ i ∈ s.erase j, g i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_erase] at hi
          rw [if_neg (Ne.symm hi.1)]
          ring
        have hG' : G = g j + ∑ i ∈ s.erase j, g i := by
          rw [hG]
          exact (Finset.add_sum_erase s g hj).symm
        calc (∑ i ∈ s, g i * (if j = i then d else d / 2))
            = g j * d + ∑ i ∈ s.erase j,
              g i * (if j = i then d else d / 2) := hsplit.symm
          _ = (d / 2) * (g j + G) := by
              rw [hdiff, hG']
              ring
      rw [h3] at h2
      have hd2 : d / 2 ≠ 0 := by linarith [hd]
      exact (mul_eq_zero.mp h2).resolve_left hd2
    have hG0 : G = 0 := by
      have hsum : ∑ j ∈ s, (g j + G) = 0 := by
        rw [Finset.sum_congr rfl heq]
        simp
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (0 : ℝ) < s.card + 1 := by
        have : 0 ≤ (s.card : ℝ) := by exact_mod_cast Nat.zero_le _
        linarith
      have hcoeff : ((s.card : ℝ) + 1) * G = 0 := by
        rw [hG] at hsum ⊢
        linarith [hsum]
      exact (mul_eq_zero.mp hcoeff).resolve_left (ne_of_gt hcard)
    have hj0 := heq j hj
    rw [hG0] at hj0
    simpa using hj0
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by
    simp [Module.finrank_pi_fintype]
  rw [hfin] at hle
  omega
