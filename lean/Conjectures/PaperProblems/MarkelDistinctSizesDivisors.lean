import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctSizesDivisors : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Function.Injective (fun c : ConjClasses G => Nat.card c.carrier) ∧ ∀ c : ConjClasses G, Nat.card c.carrier ∣ Nat.card G) := by
  intro G _ _ hall
  constructor
  · intro c d h
    exact hall c d h
  · intro c
    obtain ⟨z, rfl⟩ := ConjClasses.exists_rep c
    have h : Nat.card (MulAction.orbit (ConjAct G) z) *
        Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
    rw [ConjAct.orbit_eq_carrier_conjClasses] at h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) z), ?_⟩
    rw [h]
    exact Nat.card_congr ConjAct.toConjAct.toEquiv
