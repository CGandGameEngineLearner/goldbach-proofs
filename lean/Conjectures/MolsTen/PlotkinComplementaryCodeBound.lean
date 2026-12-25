import Mathlib

theorem Conjectures.MolsTen.PlotkinComplementaryCodeBound : ∀ (n : ℕ), 0 < n → ∀ C : Finset (Fin n → Bool), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → (Finset.univ.filter (fun i => x i ≠ y i)).card = n) → C.card ≤ 2 := by
  intro n hn C hdist
  classical
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hinj : Set.InjOn (fun x : Fin n → Bool => x i0) C := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hdist x hx y hy hne
    have hlt : (Finset.univ.filter (fun i => x i ≠ y i)).card < n := by
      have hss : Finset.univ.filter (fun i => x i ≠ y i) ⊂ Finset.univ := by
        refine Finset.ssubset_iff.mpr ⟨i0, ?_, ?_⟩
        · simp [hxy]
        · intro i _
          exact Finset.mem_univ i
      have := Finset.card_lt_card hss
      rwa [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hle := Finset.card_le_card_of_injOn (fun x : Fin n → Bool => x i0)
    (fun x _ => Finset.mem_univ (x i0)) hinj
  simpa using hle
