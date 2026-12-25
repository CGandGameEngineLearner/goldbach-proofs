import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctInvertingElement : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ c ^ 2 * z = z * c ^ 2) := by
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
  have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine ⟨c, hc, ?_⟩
  have h1 : c * z = z⁻¹ * c := by
    have h := congrArg (fun w => w * c) hc
    simpa [mul_assoc] using h
  have h2 : c * z⁻¹ = z * c := by
    have e : c * z⁻¹ * c⁻¹ = z := by
      have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
      rw [ee, hc, inv_inv]
    have h := congrArg (fun w => w * c) e
    simpa [mul_assoc] using h
  calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
    _ = c * (z⁻¹ * c) := by rw [h1]
    _ = (c * z⁻¹) * c := by rw [mul_assoc]
    _ = (z * c) * c := by rw [h2]
    _ = z * c ^ 2 := by rw [sq, mul_assoc]
