import Mathlib

theorem Conjectures.PaperProblems.MarkelClassSizeDvdGroupOrder : (∀ (G : Type) [Group G] [Fintype G] (z : G), Nat.card (ConjClasses.mk z).carrier ∣ Nat.card G) := by
  intro G _ _ z
  have h : Nat.card (MulAction.orbit (ConjAct G) z) *
      Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
  rw [ConjAct.orbit_eq_carrier_conjClasses] at h
  refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) z), ?_⟩
  rw [h]
  exact Nat.card_congr ConjAct.toConjAct.toEquiv
