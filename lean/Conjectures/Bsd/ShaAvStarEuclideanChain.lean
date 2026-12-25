import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanChain : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (n : ℕ) (f : ℕ → E), dist (f 0) (f n) ≤ ∑ k ∈ Finset.range n, dist (f k) (f (k + 1)) ∧ p.d (f 0) (f n) ≤ ∑ k ∈ Finset.range n, dist (f k) (f (k + 1)) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (f 0) (f n) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (∑ k ∈ Finset.range n, dist (f k) (f (k + 1))) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ {ι : Type} (s : Finset ι) (f g : ι → E), dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) ∧ p.d (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (∑ i ∈ s, f i) (∑ i ∈ s, g i) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (∑ i ∈ s, dist (f i) (g i)) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist a d ≤ dist a b + dist b c + dist c d ∧ p.d a d ≤ dist a b + dist b c + dist c d ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (dist a b + dist b c + dist c d) * Real.log 2 ∧ (b = a → c = d → dist a b + dist b c + dist c d = dist a d))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hreal2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
    intro E _ _ p hd x y
    rw [hreal p hd x y]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hchain : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n : ℕ) (f : ℕ → E),
      dist (f 0) (f n) ≤ ∑ k ∈ Finset.range n, dist (f k) (f (k + 1)) := by
    intro E _ _ n f
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        calc dist (f 0) (f (n + 1))
            ≤ dist (f 0) (f n) + dist (f n) (f (n + 1)) :=
              dist_triangle _ _ _
          _ ≤ (∑ k ∈ Finset.range n, dist (f k) (f (k + 1))) +
              dist (f n) (f (n + 1)) := by linarith [ih]
  have hsum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} (s : Finset ι) (f g : ι → E),
      dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) := by
    intro E _ _ ι s f g
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has,
          Finset.sum_insert has]
        calc dist (f a + ∑ i ∈ s, f i) (g a + ∑ i ∈ s, g i)
            ≤ dist (f a) (g a) +
              dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
              rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
              have e1 : (f a + ∑ i ∈ s, f i) - (g a + ∑ i ∈ s, g i) =
                  (f a - g a) + ((∑ i ∈ s, f i) - (∑ i ∈ s, g i)) := by
                module
              rw [e1]
              exact norm_add_le _ _
          _ ≤ dist (f a) (g a) + ∑ i ∈ s, dist (f i) (g i) := by
              linarith [ih]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd n f
    have h := hchain n f
    refine ⟨h, by rw [hd]; exact h, ?_⟩
    rw [hreal2 p hd _ _]
    exact mul_le_mul_of_nonneg_right h hlog
  · intro E _ _ p hd ι s f g
    have h := hsum s f g
    refine ⟨h, by rw [hd]; exact h, ?_⟩
    rw [hreal2 p hd _ _]
    exact mul_le_mul_of_nonneg_right h hlog
  · intro E _ _ p hd a b c d
    have h : dist a d ≤ dist a b + dist b c + dist c d := by
      calc dist a d ≤ dist a b + dist b d := dist_triangle _ _ _
        _ ≤ dist a b + (dist b c + dist c d) := by
            linarith [dist_triangle b c d]
        _ = dist a b + dist b c + dist c d := by ring
    refine ⟨h, by rw [hd]; exact h, ?_, ?_⟩
    · rw [hreal2 p hd a d]
      exact mul_le_mul_of_nonneg_right h hlog
    · intro hb hc
      rw [hb, hc]
      simp
