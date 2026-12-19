import Mathlib
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot

theorem Conjectures.Cuts.Task4027ee508181cc4c83388980 :
    ∀ [x1 : DecidablePred fun (x1 : ℕ) => ∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1] (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         (0 : ℕ) ∉ x4 →           ∃ (x8 : ℝ),             (0 : ℝ) < x8 ∧               ∃ (x9 : ℕ),                 ∀ (x10 : ℕ),                   x9 ≤ x10 →                     have x12 : Finset ℕ := {x12 ∈ Finset.Icc (1 : ℕ) x10 | ((x2.digits x12).all fun (x13 : ℕ) => Decidable.decide (x13 ∈ x4)) = Bool.true};                     have x13 : Finset ℕ := {x13 ∈ x12 | Even x13};                     let x14 : ℕ → Prop := fun (x14 : ℕ) => ∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x14;                     have x15 : Finset ℕ := Finset.filter x14 x13;                     ↑x15.card + x8 * √↑x12.card ≥ ↑x13.card := by
  have h := Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
  intro inst b hb D hD hCard _
  obtain ⟨C, hC, X₀, hX₀⟩ := h b hb D hD hCard
  refine ⟨C, hC, X₀, ?_⟩
  intro X hX
  let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
  let E := A.filter (fun n => Even n)
  let good := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  letI : DecidablePred good := inst
  change ((E.filter good).card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ)
  have hbad := hX₀ X hX
  have heq : (@Finset.filter ℕ (fun n => Even n ∧ ¬good n) (Classical.decPred _) A) =
      E.filter (fun n => ¬good n) := by
    ext n
    simp only [Finset.mem_filter, E]
    tauto
  change ((@Finset.filter ℕ (fun n => Even n ∧ ¬good n) (Classical.decPred _) A).card : ℝ)
    ≤ C * Real.sqrt (A.card : ℝ) at hbad
  rw [heq] at hbad
  have hNat := Finset.card_filter_add_card_filter_not (s := E) good
  have hReal : (((E.filter good).card : ℕ) : ℝ) +
      (((E.filter (fun n => ¬good n)).card : ℕ) : ℝ) = (E.card : ℝ) := by exact_mod_cast hNat
  linarith only [hReal, hbad]
