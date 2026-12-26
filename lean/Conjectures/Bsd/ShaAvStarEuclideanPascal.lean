import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanPascal : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d e f : ℝ) (q r : E), 0 < b → 0 < d → 0 < f → a * c * e = b * d * f → dist q r = a / b → (a / b) * (c / d) * (e / f) = 1 ∧ p.d q r = a / b)) := by
  intro E _ _ p h a b c d e f q r hb hd hf eq distqr
  refine ⟨?_, (h q r).trans distqr⟩
  rw [div_mul_div_comm, div_mul_div_comm, eq, div_self (by positivity)]
