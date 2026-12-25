import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctInverseConjugate : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, IsConj z z⁻¹) := by
  intro G _ _ hall z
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
  have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hall _ _ hsize
  exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
