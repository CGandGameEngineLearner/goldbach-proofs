import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctClassCountLeDivisors : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Nat.card (ConjClasses G) ≤ Nat.card (Nat.divisors (Nat.card G))) := by
  intro G _ _ hdist
  classical
  have hdvd : ∀ c : ConjClasses G, Nat.card c.carrier ∣ Nat.card G := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    have h : Nat.card (MulAction.orbit (ConjAct G) x) *
        Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
    rw [ConjAct.orbit_eq_carrier_conjClasses] at h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
    rw [h]
    exact Nat.card_congr ConjAct.toConjAct.toEquiv
  have hGpos : 0 < Nat.card G := by
    haveI : Nonempty G := ⟨1⟩
    exact Nat.card_pos
  have hinj : Function.Injective
      (fun c : ConjClasses G =>
        (⟨Nat.card c.carrier,
          Nat.mem_divisors.mpr ⟨hdvd c, by omega⟩⟩ :
          Nat.divisors (Nat.card G))) := by
    intro a b hab
    exact hdist a b (congrArg Subtype.val hab)
  exact Nat.card_le_card_of_injective _ hinj
