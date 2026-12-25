import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctSquareMemDerived : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ x : G, x ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) := by
  intro G _ _ hdist x
  have hinv : ∀ z : G, IsConj z z⁻¹ := by
    intro z
    have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
        x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
      intro x y hx
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
      obtain ⟨c, hc⟩ := isConj_iff.mp hx
      rw [isConj_iff]
      exact ⟨c, by rw [← hc]; group⟩
    have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
        Nat.card (ConjClasses.mk z).carrier :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1⁻¹, by
            have h := key x.1 z⁻¹ x.2
            simpa using h⟩
          invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
          left_inv := fun x => by ext; simp
          right_inv := fun x => by ext; simp }
    have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
    exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
  obtain ⟨c, hc⟩ := isConj_iff.mp (hinv x)
  have hmem : c * x * c⁻¹ * x⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top x)
  have heq : c * x * c⁻¹ * x⁻¹ = (x ^ 2)⁻¹ := by rw [hc]; group
  have h2 := inv_mem hmem
  rwa [heq, inv_inv] at h2
