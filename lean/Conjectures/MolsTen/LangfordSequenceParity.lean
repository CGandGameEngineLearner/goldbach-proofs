import Mathlib

theorem Conjectures.MolsTen.LangfordSequenceParity : ∀ (n : ℕ) (a b : Fin n → Fin (2 * n)), (∀ i : Fin n, (b i).val = (a i).val + i.val + 2) → Function.Injective (Sum.elim a b) → n % 4 = 0 ∨ n % 4 = 3 := by
  intro n a b hdist hinj
  classical
  have hbij : Function.Bijective (Sum.elim a b) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hinj, ?_⟩
    simp [two_mul]
  have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, i % 2 = m / 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  have hoddpos : ∑ x : Fin (2 * n), x.val % 2 = n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i % 2) (2 * n), hrange]
    omega
  have hoddval : ∑ i : Fin n, i.val % 2 = n / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i % 2) n, hrange]
  have hsum : (∑ i : Fin n, ((a i).val % 2 + (b i).val % 2)) = n := by
    have h1 : ∑ x : Fin (2 * n), x.val % 2
        = ∑ y : Fin n ⊕ Fin n, (Sum.elim a b y).val % 2 :=
      (Fintype.sum_bijective (Sum.elim a b) hbij
        (fun y => (Sum.elim a b y).val % 2) (fun x => x.val % 2)
        (fun y => rfl)).symm
    rw [hoddpos] at h1
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    rw [← Finset.sum_add_distrib] at h1
    exact h1.symm
  have hmod : n % 2 = (n / 2) % 2 := by
    have hcast : ((n : ℕ) : ZMod 2) = ((n / 2 : ℕ) : ZMod 2) := by
      calc ((n : ℕ) : ZMod 2)
          = ((∑ i : Fin n, ((a i).val % 2 + (b i).val % 2) : ℕ) : ZMod 2) := by
            rw [hsum]
        _ = ∑ i : Fin n, (i.val : ZMod 2) := by
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            have hb : ((b i).val : ZMod 2)
                = ((a i).val : ZMod 2) + i.val + 2 := by
              rw [hdist i]
              push_cast
              ring
            rw [ZMod.natCast_mod, ZMod.natCast_mod, hb]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            linear_combination (((a i).val : ZMod 2) + 1) * h2
        _ = ((n / 2 : ℕ) : ZMod 2) := by
            rw [← hoddval]
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            exact_mod_cast (ZMod.natCast_mod i.val 2).symm
    exact (ZMod.natCast_eq_natCast_iff n (n / 2) 2).mp hcast
  have e1 : n = 2 * (n / 2) + n % 2 := by omega
  have e2 : n / 2 = 2 * ((n / 2) / 2) + (n / 2) % 2 := by omega
  have hc1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hc2 : (n / 2) % 2 = 0 ∨ (n / 2) % 2 = 1 := by omega
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · left
    have hn : n = 4 * ((n / 2) / 2) := by omega
    omega
  · rw [h1, h2] at hmod
    norm_num at hmod
  · rw [h1, h2] at hmod
    norm_num at hmod
  · right
    have hn : n = 4 * ((n / 2) / 2) + 3 := by omega
    omega
