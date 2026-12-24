import Mathlib

theorem Conjectures.CenterManuscripts.MazurTorsorCount : (by
  classical
  exact ∀ (X G : Type) [AddCommGroup G] (e : X ≃ G) (d : ℕ), 0 < d → ∀ a : G, let B := {x : X | a + d • e x ∈ AddCommGroup.torsion G}; B.Nonempty → Nonempty (B ≃ ↥(AddCommGroup.torsion G))) := by
  classical
  intro X G _ e d hd a B ⟨x₀, hx₀⟩
  have hmem : ∀ x : X, x ∈ B ↔ e x - e x₀ ∈ AddCommGroup.torsion G := by
    intro x
    change a + d • e x ∈ AddCommGroup.torsion G ↔ e x - e x₀ ∈ AddCommGroup.torsion G
    constructor
    · intro hx
      have hsub : (a + d • e x) - (a + d • e x₀) ∈ AddCommGroup.torsion G :=
        (AddCommGroup.torsion G).sub_mem hx hx₀
      have heq : (a + d • e x) - (a + d • e x₀) = d • (e x - e x₀) := by
        rw [smul_sub]; abel
      rw [heq] at hsub
      rcases (isOfFinAddOrder_iff_nsmul_eq_zero.mp hsub) with ⟨n, hn_pos, hn⟩
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n * d, Nat.mul_pos hn_pos hd, ?_⟩
      rwa [mul_smul]
    · intro hsub
      have hmul : d • (e x - e x₀) ∈ AddCommGroup.torsion G := by
        rcases (isOfFinAddOrder_iff_nsmul_eq_zero.mp hsub) with ⟨n, hn_pos, hn⟩
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
        rw [smul_comm, hn, smul_zero]
      have hadd : (a + d • e x₀) + d • (e x - e x₀) ∈ AddCommGroup.torsion G :=
        (AddCommGroup.torsion G).add_mem hx₀ hmul
      have heq : (a + d • e x₀) + d • (e x - e x₀) = a + d • e x := by
        rw [smul_sub]; abel
      rwa [heq] at hadd
  refine ⟨{
    toFun := fun x => ⟨e x.1 - e x₀, (hmem x.1).mp x.2⟩
    invFun := fun t => ⟨e.symm (t.1 + e x₀), (hmem _).mpr (by simpa using t.2)⟩
    left_inv := fun x => by ext; simp
    right_inv := fun t => by ext; simp
  }⟩
