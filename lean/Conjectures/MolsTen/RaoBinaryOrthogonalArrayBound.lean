import Mathlib

theorem Conjectures.MolsTen.RaoBinaryOrthogonalArrayBound : ∀ (k N : ℕ) (row : Fin N → Fin k → Bool), 0 < N → (∀ i : Fin k, (Finset.univ.filter (fun j => row j i = true)).card * 2 = N) → (∀ i i' : Fin k, i ≠ i' → ∀ a b : Bool, (Finset.univ.filter (fun j => row j i = a ∧ row j i' = b)).card * 4 = N) → k + 1 ≤ N := by
  intro k N row hN hbal hpair
  classical
  set c : Fin k → Fin N → ℝ :=
    fun i j => if row j i = true then 1 else -1 with hc
  have hbal_sum : ∀ i : Fin k, ∑ j : Fin N, c i j = 0 := by
    intro i
    have hterm : ∀ j : Fin N, c i j
        = 2 * (if row j i = true then (1 : ℝ) else 0) - 1 := by
      intro j
      rw [hc]
      simp only []
      cases h : row j i <;> norm_num [h]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    have hconst : ∑ _j : Fin N, (1 : ℝ) = N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hconst]
    have h := hbal i
    have h2 : ((Finset.univ.filter (fun j => row j i = true)).card : ℝ) * 2
        = N := by exact_mod_cast h
    linarith [h2]
  have hortho : ∀ i i' : Fin k, i ≠ i' → ∑ j : Fin N, c i j * c i' j = 0 := by
    intro i i' hi
    have hterm : ∀ j : Fin N, c i j * c i' j
        = 2 * (if row j i = row j i' then (1 : ℝ) else 0) - 1 := by
      intro j
      rw [hc]
      simp only []
      cases h1 : row j i <;> cases h2 : row j i' <;> norm_num [h1, h2]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    have hconst : ∑ _j : Fin N, (1 : ℝ) = N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hconst]
    have hTT := hpair i i' hi true true
    have hFF := hpair i i' hi false false
    have heq : (Finset.univ.filter (fun j => row j i = row j i'))
        = (Finset.univ.filter
            (fun j => row j i = true ∧ row j i' = true))
          ∪ (Finset.univ.filter
            (fun j => row j i = false ∧ row j i' = false)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases h1 : row j i <;> cases h2 : row j i' <;> norm_num [h1, h2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j => row j i = true ∧ row j i' = true))
        (Finset.univ.filter (fun j => row j i = false ∧ row j i' = false)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rw [hj1.1] at hj2
      exact absurd hj2.1 (by decide)
    have hcard : (Finset.univ.filter (fun j => row j i = row j i')).card * 2
        = N := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
      omega
    have h2 : ((Finset.univ.filter (fun j => row j i = row j i')).card : ℝ) * 2
        = N := by exact_mod_cast hcard
    linarith [h2]
  set v : Fin (k + 1) → Fin N → ℝ := Fin.cons (fun _ => 1) c with hv
  have hdot : ∀ a b : Fin (k + 1),
      ∑ t : Fin N, v a t * v b t = if a = b then (N : ℝ) else 0 := by
    intro a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i', rfl⟩
    · simp [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · have hne : (0 : Fin (k + 1)) ≠ Fin.succ i' :=
        Ne.symm (Fin.succ_ne_zero i')
      rw [if_neg hne]
      simp only [hv, Fin.cons_zero, Fin.cons_succ]
      simp only [one_mul]
      exact hbal_sum i'
    · have hne : Fin.succ i ≠ (0 : Fin (k + 1)) :=
        Fin.succ_ne_zero i
      rw [if_neg hne]
      simp only [hv, Fin.cons_zero, Fin.cons_succ]
      simp only [mul_one]
      exact hbal_sum i
    · by_cases hii : i = i'
      · subst hii
        rw [if_pos rfl]
        simp only [hv, Fin.cons_succ]
        have hterm : ∀ t : Fin N, c i t * c i t = 1 := by
          intro t
          rw [hc]
          simp only []
          cases h : row t i <;> simp [h]
        rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · have hne : Fin.succ i ≠ Fin.succ i' := by
          simp [hii]
        rw [if_neg hne]
        simp only [hv, Fin.cons_succ]
        exact hortho i i' hii
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hcoord : ∀ t : Fin N, ∑ i ∈ s, g i * v i t = 0 := by
      intro t
      have h := congrFun hsum t
      simpa [Finset.sum_apply] using h
    have hdotj : ∑ i ∈ s, g i * (∑ t : Fin N, v j t * v i t) = 0 := by
      calc ∑ i ∈ s, g i * (∑ t : Fin N, v j t * v i t)
          = ∑ i ∈ s, ∑ t : Fin N, v j t * (g i * v i t) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t : Fin N, ∑ i ∈ s, v j t * (g i * v i t) := Finset.sum_comm
        _ = ∑ t : Fin N, v j t * (∑ i ∈ s, g i * v i t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [hcoord t, mul_zero]
    have hterm : ∀ i ∈ s, g i * (∑ t : Fin N, v j t * v i t)
        = if i = j then g i * N else 0 := by
      intro i _
      rw [hdot j i]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' s j (fun i => g i * N), if_pos hj] at hdotj
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    rcases mul_eq_zero.mp hdotj with h | h
    · exact h
    · exact absurd h hN'
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  exact hle
