import Mathlib

theorem Conjectures.GeneralizedRamanujan.TwistedFixedTrace : (by
  classical
  exact ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] (p q : Y → X) (F : Equiv.Perm X), let A : Matrix X X ℕ := fun i j => (Finset.univ.filter fun y => p y=i ∧ q y=j).card; let B : Matrix X X ℕ := fun i j => if F i=j then 1 else 0; (A*B).trace=(Finset.univ.filter fun y => p y=F (q y)).card) := by
  classical
  intro X Y _ _ _ p q F
  dsimp only
  set A : Matrix X X ℕ := fun i j => (Finset.univ.filter fun y => p y = i ∧ q y = j).card with hA
  set B : Matrix X X ℕ := fun i j => if F i = j then 1 else 0 with hB
  change (A * B).trace = (Finset.univ.filter fun y => p y = F (q y)).card
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  change (∑ i, ∑ j, A i j * (if F j = i then 1 else 0)) =
    (Finset.univ.filter fun y => p y = F (q y)).card
  have htrace : (∑ i, ∑ j, A i j * (if F j = i then 1 else 0)) = ∑ j, A (F j) j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_eq_single (F j)]
    · simp
    · intro i _ hne
      have hne' : F j ≠ i := fun h => hne h.symm
      simp [hne']
    · intro h
      exact False.elim (h (Finset.mem_univ (F j)))
  rw [htrace]
  let s : Finset Y := Finset.univ.filter fun y => p y = F (q y)
  have hfib : ∀ j, (s.filter fun y => q y = j).card = A (F j) j := by
    intro j
    change (s.filter fun y => q y = j).card =
      (Finset.univ.filter fun y => p y = F j ∧ q y = j).card
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨hp, hq⟩
      refine ⟨?_, hq⟩
      rw [hq] at hp
      exact hp
    · rintro ⟨hp, hq⟩
      refine ⟨?_, hq⟩
      rw [hq]
      exact hp
  have hsumA : (∑ j, A (F j) j) = s.card := by
    calc
      ∑ j, A (F j) j = ∑ j, (s.filter fun y => q y = j).card := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact (hfib j).symm
      _ = (s.filter fun y => q y ∈ (Finset.univ : Finset X)).card := by
        simpa using (Finset.sum_card_fiberwise_eq_card_filter s Finset.univ q)
      _ = s.card := by simp
  simpa [s] using hsumA
