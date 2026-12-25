import Mathlib

theorem Conjectures.MolsTen.TakasakiQuandleIdentities : ∀ (G : Type) [AddCommGroup G], (∀ x : G, 2 • x - x = x) ∧ (∀ y : G, Function.Bijective (fun x : G => 2 • y - x)) ∧ (∀ x y z : G, 2 • z - (2 • y - x) = 2 • (2 • z - y) - (2 • z - x)) ∧ (∀ x y : G, 2 • y - (2 • y - x) = x) := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [two_smul]
  · intro y
    have hinv : Function.Involutive (fun x : G => 2 • y - x) := by
      intro x
      simp only [two_smul]
      abel
    exact hinv.bijective
  · intro x y z
    simp only [two_smul]
    abel
  · intro x y
    simp only [two_smul]
    abel
