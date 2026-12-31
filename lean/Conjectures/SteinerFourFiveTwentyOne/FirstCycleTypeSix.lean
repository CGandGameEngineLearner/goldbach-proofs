import Mathlib
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Design
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Catalogue

theorem Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix : (by
    classical
    exact
      let M := fun (D : Finset (Finset (Fin 21))) (T B : Finset (Fin 21)) =>
        (D.filter (fun C => T ⊆ C ∧ C ≠ B)).image (fun C => C \ T)
      let count := fun (X : Finset (Fin 21)) (E : Finset (Finset (Fin 21))) (n : ℕ) =>
        ((X.powersetCard n).filter (fun S => ∀ e ∈ E, e ⊆ S ∨ Disjoint e S)).card
      let rank := fun (X : Finset (Fin 21)) (E : Finset (Finset (Fin 21))) =>
        let a := count X E 4
        let b := count X E 6
        if 3 ≤ a then 1 else if 2 ≤ a then 2 else
        if 1 ≤ a then (if 1 ≤ b then 3 else 4) else
        if 1 ≤ b then 5 else if 1 ≤ count X E 8 then 6 else 7
      let occurs := fun (D : Finset (Finset (Fin 21))) (k : ℕ) =>
        ∃ B ∈ D, ∃ T ⊆ B, ∃ U ⊆ B, T.card = 3 ∧ U.card = 3 ∧ (T ∩ U).card = 2 ∧
          rank (Finset.univ \ B) (M D T B ∪ M D U B) = k
      ∀ D : Finset (Finset (Fin 21)),
        ((∀ B ∈ D, B.card = 5) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 →
          ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B)) →
        (occurs D 6 ∧ ∀ j, occurs D j → 6 ≤ j) → False) := by
  dsimp only
  intro D h h6
  obtain ⟨G,hG⟩ := Sts19Six.Bridge.build_table h h6.1 h6.2
  exact Sts19Six.noCanon G hG
