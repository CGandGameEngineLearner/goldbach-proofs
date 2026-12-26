import Mathlib
import Conjectures.PaperProblems.MarkelDistinctDerivedInvertedEvenOrder

theorem Conjectures.PaperProblems.MarkelDistinctDerivedInverseConjugate : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ orderOf z = p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ z⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ z⁻¹ ≠ z ∧ IsConj z z⁻¹) := by
  intro G _ _ h hn
  obtain ⟨p,z,c,hp,ho,hz,hd,hi,_,hne⟩ :=
    Conjectures.PaperProblems.MarkelDistinctDerivedInvertedEvenOrder G h hn
  refine ⟨p,z,hp,ho,hz,hd,Subgroup.inv_mem _ hd,?_,?_⟩
  · intro he
    apply hne
    calc
      c * z = (c * z * c⁻¹) * c := by group
      _ = z * c := by rw [hi, he]
  · exact isConj_iff.mpr ⟨c, hi⟩
