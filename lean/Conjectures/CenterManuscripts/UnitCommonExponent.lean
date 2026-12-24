import Mathlib

theorem Conjectures.CenterManuscripts.UnitCommonExponent : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); ∀ s : Finset K, (∀ x ∈ s, U x) → ∃ n : ℕ, ∀ x ∈ s, IsIntegral ℤ (b^n*x) ∧ IsIntegral ℤ (b^n*x⁻¹)) := by
  intro K _ _ b _ hb U s
  classical
  have ext (x : K) (i j : ℕ) (h : IsIntegral ℤ (b^i*x)) (le : i ≤ j) :
      IsIntegral ℤ (b^j*x) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm, pow_add, mul_assoc]
    exact (hb.pow k).mul h
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,by simp⟩
  | @insert a s ha ih =>
    intro h
    obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨k,hk⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨i+j+k,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨ext _ _ _ hi (by omega),ext _ _ _ hj (by omega)⟩
    · exact ⟨ext _ _ _ (hk x hx).1 (by omega),ext _ _ _ (hk x hx).2 (by omega)⟩
