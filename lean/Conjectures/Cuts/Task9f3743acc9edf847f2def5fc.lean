import Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
import Conjectures.Cuts.Task13a644f13680834761747a0d
import Conjectures.Cuts.Cut527d31b21a9922b5bad27671

theorem Conjectures.Cuts.Task9f3743acc9edf847f2def5fc : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) :=
  Conjectures.Cuts.Cut527d31b21a9922b5bad27671
    Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
    Conjectures.Cuts.Task13a644f13680834761747a0d
