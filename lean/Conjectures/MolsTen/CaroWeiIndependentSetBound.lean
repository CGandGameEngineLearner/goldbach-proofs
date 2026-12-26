import Mathlib

theorem Conjectures.MolsTen.CaroWeiIndependentSetBound : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → ∃ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, adj u v = false) ∧ ∑ v, 1 / (((Finset.univ.filter (fun w => adj v w = true)).card : ℝ) + 1) ≤ (S.card : ℝ) := by
  intro n adj hdiag hsymm
  classical
  have key : ∀ k : ℕ, ∀ s : Finset (Fin n), s.card = k →
      ∃ S : Finset (Fin n), S ⊆ s ∧ (∀ u ∈ S, ∀ v ∈ S, adj u v = false) ∧
        ∑ v ∈ s, 1 / (((s.filter (fun w => adj v w = true)).card : ℝ) + 1) ≤ (S.card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hcard
      by_cases hs : s = ∅
      · subst hs
        exact ⟨∅, by simp, by simp, by simp⟩
      · obtain ⟨v₀, hv₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s
          (fun u => (s.filter (fun w => adj u w = true)).card) ⟨v₀, hv₀⟩
        set d : Fin n → ℕ := fun u => (s.filter (fun w => adj u w = true)).card with hd
        set N : Finset (Fin n) := insert v (s.filter (fun w => adj v w = true)) with hN
        have hvN : v ∉ s.filter (fun w => adj v w = true) := by simp [hdiag v]
        have hNcard : N.card = d v + 1 := by
          rw [hN, Finset.card_insert_of_notMem hvN]
        have hNs : N ⊆ s := by
          intro u hu
          simp only [hN, Finset.mem_insert, Finset.mem_filter] at hu
          rcases hu with rfl | hu
          · exact hv
          · exact hu.1
        have hcard' : (s \ N).card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          constructor
          · exact Finset.sdiff_subset
          · intro hsub
            have hvmem : v ∈ s \ N := hsub hv
            simp [hN] at hvmem
        obtain ⟨S, hSsub, hSindep, hSsum⟩ := ih (s \ N).card hcard' (s \ N) rfl
        have hvS : v ∉ S := by
          intro h
          have := hSsub h
          simp [hN] at this
        have hSsub_s : S ⊆ s := fun u hu => (Finset.mem_sdiff.mp (hSsub hu)).1
        refine ⟨insert v S, ?_, ?_, ?_⟩
        · intro u hu
          simp only [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact hv
          · exact hSsub_s hu
        · intro u hu w hw
          simp only [Finset.mem_insert] at hu hw
          have hnotadj : ∀ x ∈ S, adj v x = false := by
            intro x hx
            have hxdiff := hSsub hx
            have hxN : x ∉ N := (Finset.mem_sdiff.mp hxdiff).2
            have hxs : x ∈ s := (Finset.mem_sdiff.mp hxdiff).1
            cases h : adj v x with
            | false => rfl
            | true =>
              exfalso
              apply hxN
              simp [hN, hxs, h]
          rcases hu with hu_eq | hu <;> rcases hw with hw_eq | hw
          · rw [hu_eq, hw_eq]; exact hdiag v
          · rw [hu_eq]; exact hnotadj w hw
          · rw [hw_eq, hsymm u v]; exact hnotadj u hu
          · exact hSindep u hu w hw
        · have hsplit : ∑ u ∈ s, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
              = (∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1))
                + ∑ u ∈ s \ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1) := by
            rw [← Finset.sum_sdiff hNs, add_comm]
          have hNsum : ∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1) ≤ 1 := by
            calc ∑ u ∈ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
                ≤ ∑ _u ∈ N, 1 / ((d v : ℝ) + 1) := by
                  apply Finset.sum_le_sum
                  intro u hu
                  apply one_div_le_one_div_of_le (by positivity)
                  have hle : d v ≤ d u := hmin u (hNs hu)
                  simp only [hd]
                  exact_mod_cast Nat.add_le_add_right hle 1
              _ = 1 := by
                  rw [Finset.sum_const, hNcard, nsmul_eq_mul]
                  push_cast
                  exact mul_one_div_cancel (by positivity)
          have hdiffsum : ∑ u ∈ s \ N, 1 / (((s.filter (fun w => adj u w = true)).card : ℝ) + 1)
              ≤ ∑ u ∈ s \ N, 1 / ((((s \ N).filter (fun w => adj u w = true)).card : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro u _
            apply one_div_le_one_div_of_le (by positivity)
            have hle : ((s \ N).filter (fun w => adj u w = true)).card
                ≤ (s.filter (fun w => adj u w = true)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
            exact_mod_cast Nat.add_le_add_right hle 1
          have hcardinsert : (insert v S).card = S.card + 1 :=
            Finset.card_insert_of_notMem hvS
          rw [hsplit, hcardinsert]
          push_cast
          linarith [hNsum, hdiffsum, hSsum]
  obtain ⟨S, -, hindep, hsum⟩ := key n Finset.univ (by simp)
  exact ⟨S, hindep, hsum⟩
