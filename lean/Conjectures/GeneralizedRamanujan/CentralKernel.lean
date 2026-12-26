import Mathlib


theorem Conjectures.GeneralizedRamanujan.CentralKernel : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (I : Type) (χ : I → V →+ ℤ) , ∃ L : AddSubgroup V, (∀ x, (x ∈ L ↔ ∀ i, χ i x=0)) ∧ ∀ (n : ℕ), 0 < n → ∀ x, n • x ∈ L → x ∈ L) := by
  intro V _ I χ
  let L : AddSubgroup V := ⨅ i, (χ i).ker
  have mem (x : V) : x ∈ L ↔ ∀ i, χ i x = 0 := by
    simp [L, AddSubgroup.mem_iInf]
  refine ⟨L, mem, ?_⟩
  intro n hn x hx
  apply (mem x).mpr
  intro i
  have h := (mem _).mp hx i
  rw [map_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)
