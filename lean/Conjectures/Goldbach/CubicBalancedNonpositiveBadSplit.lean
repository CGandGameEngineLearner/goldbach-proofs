import Mathlib

theorem Conjectures.Goldbach.CubicBalancedNonpositiveBadSplit : (∀ (P : Polynomial ℤ) (N : ℕ),
  Finset.card (@Finset.filter ℕ (fun n : ℕ => ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2)
    (Classical.decPred _) (Finset.Icc 1 N)) =
    Finset.card ((Finset.Icc 1 N).filter (fun n : ℕ => P.eval (n : ℤ) ≤ 0)) +
    Finset.card (@Finset.filter ℕ (fun n : ℕ => 0 < P.eval (n : ℤ) ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2)
      (Classical.decPred _) (Finset.Icc 1 N))) := by
  intro P N
  have hbad : ∀ n : ℕ, P.eval (n : ℤ) ≤ 0 →
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 := by
    intro n hn ⟨p, q, hp, hq, hsum, _habs⟩
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hunion :
      (@Finset.filter ℕ (fun n : ℕ => ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2)
        (Classical.decPred _) (Finset.Icc 1 N)) =
        ((Finset.Icc 1 N).filter (fun n : ℕ => P.eval (n : ℤ) ≤ 0)) ∪
        (@Finset.filter ℕ (fun n : ℕ => 0 < P.eval (n : ℤ) ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
              (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2)
          (Classical.decPred _) (Finset.Icc 1 N)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hn, hbadn⟩
      by_cases h : P.eval (n : ℤ) ≤ 0
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, by linarith, hbadn⟩
    · rintro (⟨hn, h⟩ | ⟨hn, _hpos, hbadn⟩)
      · exact ⟨hn, hbad n h⟩
      · exact ⟨hn, hbadn⟩
  have hdis : Disjoint ((Finset.Icc 1 N).filter (fun n : ℕ => P.eval (n : ℤ) ≤ 0))
      (@Finset.filter ℕ (fun n : ℕ => 0 < P.eval (n : ℤ) ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
            (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2)
        (Classical.decPred _) (Finset.Icc 1 N)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    linarith [hn1.2, hn2.2.1]
  rw [hunion, Finset.card_union_of_disjoint hdis]
