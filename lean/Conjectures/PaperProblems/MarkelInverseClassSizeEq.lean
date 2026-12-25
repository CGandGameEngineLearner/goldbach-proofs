import Mathlib

theorem Conjectures.PaperProblems.MarkelInverseClassSizeEq : (∀ (G : Type) [Group G] [Fintype G] (z : G), Nat.card (ConjClasses.mk z⁻¹).carrier = Nat.card (ConjClasses.mk z).carrier) := by
  intro G _ _ z
  have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
      x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
    intro x y hx
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
    obtain ⟨c, hc⟩ := isConj_iff.mp hx
    rw [isConj_iff]
    exact ⟨c, by rw [← hc]; group⟩
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1⁻¹, by
        have h := key x.1 z⁻¹ x.2
        simpa using h⟩
      invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
