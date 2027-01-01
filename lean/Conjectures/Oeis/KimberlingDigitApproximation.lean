import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Transition

theorem Conjectures.Oeis.KimberlingDigitApproximation : (by
  exact (∀ a b c : ℕ → ℕ,
    a 0 = 1 → b 0 = 2 → c 0 = 3 →
    (∀ n : ℕ,
      let used (x : ℕ) : Prop := ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i;
      IsLeast {k : ℕ | 2 * b n ≤ k ∧ ¬ used k} (a (n + 1)) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ used k ∧ k ≠ a (n + 1)} (b (n + 1)) ∧
      c (n + 1) = a (n + 1) + b (n + 1)) →
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
    ∀ k : ℕ, 2 ≤ k → ∀ p q r : ℂ, ∀ t : ℝ, 0 < t →
    let rank (f : ℕ → ℕ) (n : ℕ) := ((Finset.range n).filter (fun i => f i ≤ n)).card
    let mix (u v w : ℕ → ℕ) := fun n => p * (u n : ℂ) + q * v n + r * w n
    let regular (u : ℕ → ℂ) := FiniteDimensional ℂ (Submodule.span ℂ
      {v : ℕ → ℂ | ∃ j d : ℕ, d < k^j ∧ v = fun n => u (k^j * n + d)})
    let fits (u : ℕ → ℂ) := ∃ v : ℕ → ℂ, regular v ∧ ∃ s C : ℝ,
      0 ≤ s ∧ s < t ∧ 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖u n - v n‖ ≤ C * (n:ℝ)^s
    (fits (mix a b c) ↔ 2*p + q + 3*r = 0 ∨ σ < t) ∧
    (fits (mix (rank a) (rank b) (rank c)) ↔ (p = q ∧ q = r) ∨ σ < t))) := by
  intro a b c ha hb hc h
  have S : RankTriples.Triple a b c :=
    ⟨ha,hb,hc,fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2⟩
  obtain ⟨σ,hσ,hσ',he⟩ := S.controlled.critical S.large_errors (by decide)
  refine ⟨σ,hσ,hσ',?_⟩
  intro k hk p q r t ht rank mix regular fits
  have link (u : ℕ → ℂ) : fits u ↔ DigitRank.Fit k t u := by
    apply exists_congr
    intro v
    exact and_congr (DigitRank.Regular.iff_rank (by omega : 0 < k) v).symm Iff.rfl
  rw [link,link,← he t]
  exact ⟨S.row_rate hk ht p q r,S.count_rate hk ht p q r⟩
