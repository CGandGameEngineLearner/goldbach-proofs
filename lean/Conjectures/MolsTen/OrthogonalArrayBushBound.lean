import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayBushBound : ∀ (q k : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = q → 2 ≤ q → 2 ≤ k → ∀ (f : Fin (q * q) → Fin k → α), (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Function.Bijective (fun r => (f r j₁, f r j₂))) → k ≤ q + 1 := by
  intro q k α _ _ hcard hq hk f hpair
  classical
  obtain ⟨r₀⟩ : Nonempty (Fin (q * q)) := ⟨⟨0, by nlinarith⟩⟩
  have hfiber : ∀ j : Fin k,
      (Finset.univ.filter (fun r => f r j = f r₀ j)).card = q := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin k, j' ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        rw [hj0] at h
        exact absurd (congrArg Fin.val h) (by simp)
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    have hbij := hpair j j' (Ne.symm hj')
    set e := Equiv.ofBijective (fun r => (f r j, f r j')) hbij with he
    have hcard' : (Finset.univ.filter (fun r => f r j = f r₀ j)).card
        = (Finset.univ : Finset α).card := by
      apply Finset.card_nbij' (fun r => f r j') (fun b => e.symm (f r₀ j, b))
      · intro r _
        exact Finset.mem_univ _
      · intro b _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := e.apply_symm_apply (f r₀ j, b)
        simp only [he, Equiv.ofBijective_apply] at h
        simpa using congrArg Prod.fst h
      · intro r hr
        have hr : f r j = f r₀ j := by simpa using hr
        apply e.injective
        simp only [he, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
        exact Prod.ext hr.symm rfl
      · intro b _
        have h := e.apply_symm_apply (f r₀ j, b)
        simp only [he, Equiv.ofBijective_apply] at h
        simpa using congrArg Prod.snd h
    rw [hcard', Finset.card_univ, hcard]
  have hsum : ∑ j : Fin k,
      (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
      = k * (q - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ : Fin k => q - 1) ?_]
    · simp [Finset.sum_const, Finset.card_univ]
    · intro j _
      have heq : Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)
          = (Finset.univ.filter (fun r => f r j = f r₀ j)).erase r₀ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_comm]
      rw [heq, Finset.card_erase_of_mem (by simp), hfiber j]
  have hagree : ∀ r : Fin (q * q), r ≠ r₀ →
      (Finset.univ.filter (fun j => f r j = f r₀ j)).card ≤ 1 := by
    intro r hr
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    by_contra hne
    exact hr ((hpair j₁ j₂ hne).injective (Prod.ext hj₁ hj₂))
  have hupper : ∑ j : Fin k,
      (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
      ≤ q * q - 1 := by
    have h1 : ∀ j : Fin k,
        (Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)).card
        = ∑ r ∈ Finset.univ.erase r₀, (if f r j = f r₀ j then 1 else 0) := by
      intro j
      have hset : Finset.univ.filter (fun r => r ≠ r₀ ∧ f r j = f r₀ j)
          = (Finset.univ.erase r₀).filter (fun r => f r j = f r₀ j) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true]
        tauto
      rw [hset, Finset.card_filter]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
    calc ∑ r ∈ Finset.univ.erase r₀, ∑ j : Fin k,
          (if f r j = f r₀ j then 1 else 0)
        = ∑ r ∈ Finset.univ.erase r₀,
          (Finset.univ.filter (fun j => f r j = f r₀ j)).card := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.card_filter]
      _ ≤ ∑ _r ∈ Finset.univ.erase r₀, 1 := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
          exact hagree r hr
      _ = q * q - 1 := by
          simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
            Finset.card_univ]
  rw [hsum] at hupper
  have hfactor : q * q - 1 = (q - 1) * (q + 1) := by
    cases q with
    | zero => omega
    | succ q =>
      have h : (q + 1) * (q + 1) = q * (q + 2) + 1 := by ring
      show (q + 1) * (q + 1) - 1 = q * (q + 2)
      omega
  rw [hfactor, Nat.mul_comm k (q - 1)] at hupper
  exact Nat.le_of_mul_le_mul_left hupper (by omega)
