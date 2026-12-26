import Mathlib

theorem Conjectures.MolsTen.GreedyColoringDegreePlusOne : ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∀ i, (Finset.univ.filter (fun j => adj i j = true)).card ≤ Δ) → ∃ color : Fin n → Fin (Δ + 1), ∀ i j, adj i j = true → color i ≠ color j := by
  intro n
  induction n with
  | zero =>
      intro Δ adj _ _ _
      exact ⟨fun i => ⟨0, Nat.succ_pos Δ⟩, fun i => i.elim0⟩
  | succ n ih =>
      intro Δ adj hir hsym hdeg
      obtain ⟨c, hc⟩ := ih Δ (fun i j => adj i.castSucc j.castSucc)
        (fun i => hir i.castSucc)
        (fun i j => hsym i.castSucc j.castSucc)
        (by
          intro i
          have hle : (Finset.univ.filter
                (fun j : Fin n => adj i.castSucc j.castSucc = true)).card ≤
              (Finset.univ.filter
                (fun j : Fin (n + 1) => adj i.castSucc j = true)).card := by
            apply Finset.card_le_card_of_injOn Fin.castSucc
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro a _ b _ h
              exact Fin.castSucc_inj.mp h
          exact le_trans hle (hdeg i.castSucc))
      have hneigh : (Finset.univ.filter
            (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).card ≤ Δ := by
        have hle : (Finset.univ.filter
              (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).card ≤
            (Finset.univ.filter
              (fun j : Fin (n + 1) => adj (Fin.last n) j = true)).card := by
          apply Finset.card_le_card_of_injOn Fin.castSucc
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro a _ b _ h
            exact Fin.castSucc_inj.mp h
        exact le_trans hle (hdeg (Fin.last n))
      have himg : ((Finset.univ.filter
            (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).image c).card < Δ + 1 :=
        lt_of_le_of_lt (le_trans Finset.card_image_le hneigh) (Nat.lt_succ_self Δ)
      obtain ⟨newcolor, -, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := (Finset.univ.filter
          (fun j : Fin n => adj (Fin.last n) j.castSucc = true)).image c)
        (t := (Finset.univ : Finset (Fin (Δ + 1))))
        (by rw [Finset.card_univ, Fintype.card_fin]; exact himg)
      have hcases : ∀ i : Fin (n + 1), i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
        intro i
        by_cases h : i.val = n
        · exact Or.inl (Fin.ext (by simp [h]))
        · have hi := i.isLt
          exact Or.inr ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      refine ⟨Fin.lastCases newcolor c, ?_⟩
      intro i j hij
      obtain rfl | ⟨i, rfl⟩ := hcases i
      · obtain rfl | ⟨j, rfl⟩ := hcases j
        · rw [hir] at hij
          exact absurd hij (by simp)
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro hEq
          apply hnew
          rw [hEq]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩, rfl⟩
      · obtain rfl | ⟨j, rfl⟩ := hcases j
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro hEq
          apply hnew
          rw [← hEq]
          have hji : adj (Fin.last n) i.castSucc = true := by
            rw [← hsym]
            exact hij
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩, rfl⟩
        · simp only [Fin.lastCases_castSucc]
          exact hc i j hij
