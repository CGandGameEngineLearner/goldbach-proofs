import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Common
namespace TS

variable {E : Type} [Field E] (A : Subfield E) (O : ValuationSubring E)
    (H : Subgroup (M E)ˣ) (K : Subgroup H)
    (hh : ∀ x, x ∈ H ↔ ∀ i j, x.val i j ∈ A)
    (hk : ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O)


include hh in
theorem diagonalH (u : Fin 2 → E) (hn : ∀ i, u i ≠ 0) (hu : ∀ i, u i ∈ A) :
    ∃ a : H, a.val.val = Matrix.diagonal u ∧ a.val.inv = Matrix.diagonal (fun i => (u i)⁻¹) := by
  let d : (M E)ˣ := ⟨Matrix.diagonal u, Matrix.diagonal fun i => (u i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal]; simp [hn],
    by rw [Matrix.diagonal_mul_diagonal]; simp [hn]⟩
  have hd : d ∈ H := by
    apply (hh _).mpr
    intro i j
    change Matrix.diagonal u i j ∈ A
    rw [Matrix.diagonal_apply]
    split
    · exact hu _
    · exact A.zero_mem
  exact ⟨⟨d,hd⟩,rfl,rfl⟩

include hk in
theorem diagonalK (a : H) (u : Fin 2 → E) (he : a.val.val = Matrix.diagonal u)
    (hi : a.val.inv = Matrix.diagonal (fun i => (u i)⁻¹))
    (ho : ∀ i, u i ∈ O ∧ (u i)⁻¹ ∈ O) : a ∈ K := by
  apply (hk _).mpr
  intro i j
  rw [he,hi,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · exact ho _
  · exact ⟨O.zero_mem,O.zero_mem⟩

include hh hk in
theorem swapH : ∃ s : H, s ∈ K ∧ s.val.val 0 1 = 1 := by
  let m : M E := !![0,1;1,0]
  have hm : m * m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m, Matrix.mul_apply, Fin.sum_univ_two]
  let d : (M E)ˣ := ⟨m,m,hm,hm⟩
  have hd : d ∈ H := by
    apply (hh _).mpr
    intro i j
    change m i j ∈ A
    fin_cases i <;> fin_cases j <;> simp [m]
  refine ⟨⟨d,hd⟩,(hk _).mpr ?_,rfl⟩
  intro i j
  change m i j ∈ O ∧ m i j ∈ O
  fin_cases i <;> fin_cases j <;> simp [m]

end TS
