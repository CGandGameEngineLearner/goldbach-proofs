import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanNinePoint : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (b + c)) = dist a o / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (a + c)) = dist b o / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (a + b)) = dist c o / 2 ∧ p.d ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (b + c)) = p.d a o / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), dist o ((2 : ℝ)⁻¹ • (a + b + c - o)) = dist o (a + b + c - (2 : ℝ) • o) / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) (a + b + c - (2 : ℝ) • o) = dist o (a + b + c - (2 : ℝ) • o) / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (a + (a + b + c - (2 : ℝ) • o))) = dist a o / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), dist o a = dist o b → dist o b = dist o c → dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (b + c)) = dist a o / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (a + c)) = dist a o / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b + c - o)) ((2 : ℝ)⁻¹ • (a + b)) = dist a o / 2))) := by
  have half {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z w : E)
      (h : x - y = (2 : ℝ)⁻¹ • (z - w)) : dist x y = dist z w / 2 := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹), dist_eq_norm]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hp o a b c
    simp only [hp]
    refine ⟨half _ _ _ _ ?_, half _ _ _ _ ?_, half _ _ _ _ ?_, half _ _ _ _ ?_⟩ <;> module
  · intro E _ _ p hp o a b c
    refine ⟨half _ _ _ _ ?_, half _ _ _ _ ?_, ?_⟩
    · module
    · module
    · rw [dist_comm a o]
      apply half
      module
  · intro E _ _ p hp o a b c hab hbc
    rw [dist_comm a o]
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_comm o a]
      apply half
      module
    · rw [hab, dist_comm o b]
      apply half
      module
    · rw [hab, hbc, dist_comm o c]
      apply half
      module
