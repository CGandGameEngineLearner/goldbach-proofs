import Mathlib

theorem Conjectures.CenterManuscripts.MazurTranslateFibre : (by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (d : ℕ), 0 < d → ∀ a x y : G, a + d • y ∈ AddCommGroup.torsion G → (a + d • x ∈ AddCommGroup.torsion G ↔ x - y ∈ AddCommGroup.torsion G)) := by
  intro G _ d hd a x y hy
  have ht : d • (x-y) = (a + d • x) - (a + d • y) := by
    rw [smul_sub, add_sub_add_left_eq_sub]
  suffices d • (x-y) ∈ AddCommGroup.torsion G ↔ x-y ∈ AddCommGroup.torsion G by
    rw [← this, ht]
    exact ⟨fun h => sub_mem h hy, fun h => by simpa only [sub_add_cancel] using add_mem h hy⟩
  constructor
  · simp only [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, he⟩
    exact ⟨n*d, Nat.mul_pos hn hd, by rw [mul_smul]; exact he⟩
  · intro h
    exact (AddCommGroup.torsion G).nsmul_mem h d
