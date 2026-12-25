import Mathlib
import Conjectures.PaperProblems.MarkelDistinctDerivedOddPrimeElement



theorem Conjectures.PaperProblems.MarkelDistinctDerivedCardOddPrimeDvd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card ↥⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) := by
  intro G _ _ h ne
  obtain ⟨p,z,prime,odd,hz,e⟩ :=
    Conjectures.PaperProblems.MarkelDistinctDerivedOddPrimeElement G h ne
  refine ⟨p,prime,odd,?_⟩
  let D : Subgroup G := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
  have b := orderOf_dvd_natCard (⟨z,hz⟩ : D)
  rwa [← Subgroup.orderOf_coe, e] at b
