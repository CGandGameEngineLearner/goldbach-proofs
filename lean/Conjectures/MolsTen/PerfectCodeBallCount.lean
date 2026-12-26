import Mathlib

theorem Conjectures.MolsTen.PerfectCodeBallCount : ∀ (n e : ℕ) (C : Finset (Fin n → Bool)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i ≠ c i)).card ≤ e)) (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i ≠ c' i)).card ≤ e))) → (∀ y : Fin n → Bool, ∃ c ∈ C, (Finset.univ.filter (fun i : Fin n => y i ≠ c i)).card ≤ e) → C.card * (Finset.univ.filter (fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i ≠ false)).card ≤ e)).card = 2 ^ n := by
  intro n e C hdisj hcover
  classical
  set ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter (fun y => (Finset.univ.filter (fun i => y i ≠ c i)).card ≤ e)
    with hball
  set V := (Finset.univ.filter (fun y : Fin n → Bool =>
    (Finset.univ.filter (fun i => y i ≠ false)).card ≤ e)).card with hV
  -- translation by xor with c preserves distance to c as weight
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
  have hunion : C.biUnion ball = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨c, hcC, hc⟩ := hcover y
    exact ⟨c, hcC, by
      rw [hball]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc⟩
  have h := congrArg Finset.card hunion
  rw [Finset.card_biUnion, Finset.card_univ] at h
  · rw [Finset.sum_congr rfl (fun c _ => hcardball c)] at h
    simp only [Finset.sum_const, smul_eq_mul] at h
    rw [h]
    simp
  · intro c hcC c' hc'C hne
    exact hdisj c hcC c' hc'C hne
