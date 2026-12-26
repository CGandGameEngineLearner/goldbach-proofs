import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanPitot : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d r : ℝ) (q s : E), 0 < a → 0 < b → 0 < c → 0 < d → a + c = b + d → dist q s = (a + b + c + d) / 2 → (a + b + c + d) / 2 = a + c ∧ (a + b + c + d) / 2 = b + d ∧ r * ((a + b + c + d) / 2) = r * (a + c) ∧ p.d q s = a + c)) := by
  intro E _ _ p h a b c d r q s _ _ _ _ e f
  have t : (a+b+c+d)/2 = a+c := by linarith only [e]
  exact ⟨t,t.trans e,congrArg (r * ·) t,(h q s).trans (f.trans t)⟩
