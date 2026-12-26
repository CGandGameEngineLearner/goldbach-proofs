import Mathlib

theorem Conjectures.MolsTen.GilbertVarshamovCoveringCount : ∀ (n d : ℕ) (C : Finset (Fin n → Bool)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) → (∀ x : Fin n → Bool, x ∉ C → ∃ c ∈ C, (Finset.univ.filter (fun i : Fin n => x i ≠ c i)).card < d) → 2 ^ n ≤ C.card * (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i ≠ false)).card ≤ d - 1)).card := by
  intro n d C _hdist hmax
  classical
  set ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter (fun y =>
      (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ d - 1) with hball
  set V := (Finset.univ.filter (fun y : Fin n → Bool =>
    (Finset.univ.filter (fun i => y i ≠ false)).card ≤ d - 1)).card with hV
  have hcardball : ∀ c : Fin n → Bool, (ball c).card = V := by
    intro c
    rw [hball, hV]
    apply Finset.card_bij (fun y _ => fun i => y i != c i)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hdist : (Finset.univ.filter (fun i => (y i != c i) ≠ false))
          = Finset.univ.filter (fun i => y i ≠ c i) := by
        apply Finset.filter_congr
        intro i _
        cases hyi : y i <;> cases hci : c i <;> simp_all
      rw [hdist]
      exact hy
    · intro y1 _ y2 _ h
      funext i
      have hi := congrFun h i
      cases h1 : y1 i <;> cases h2 : y2 i <;> cases hc : c i <;> simp_all
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨fun i => z i != c i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdist : (Finset.univ.filter (fun i => (z i != c i) ≠ c i))
            = Finset.univ.filter (fun i => z i ≠ false) := by
          apply Finset.filter_congr
          intro i _
          cases hzi : z i <;> cases hci : c i <;> simp_all
        rw [hdist]
        exact hz
      · funext i
        cases hzi : z i <;> cases hci : c i <;> simp_all
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆ C.biUnion ball := by
    intro y _
    by_cases hyC : y ∈ C
    · rw [Finset.mem_biUnion]
      refine ⟨y, hyC, ?_⟩
      rw [hball]
      simp
    · obtain ⟨c, hcC, hc⟩ := hmax y hyC
      rw [Finset.mem_biUnion]
      refine ⟨c, hcC, ?_⟩
      rw [hball]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
    _ ≤ (C.biUnion ball).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (ball c).card := Finset.card_biUnion_le
    _ = C.card * V := by
        rw [Finset.sum_congr rfl (fun c _ => hcardball c),
          Finset.sum_const, smul_eq_mul]
