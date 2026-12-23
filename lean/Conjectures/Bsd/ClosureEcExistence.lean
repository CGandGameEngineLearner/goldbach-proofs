import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Bsd.ClosureEcExistence.EcRankZero
import Conjectures.Bsd.ClosureEcExistence.EcExistencePositive

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Existence blob 3cb6e24d29bc1eeb69a32125d95a879a1838f16c, final assembly.
-- Proves the exact frozen exported Conjectures.Bsd.SeedEc.Existence proposition.
noncomputable section

theorem Conjectures.Bsd.ClosureEcExistence : Conjectures.Bsd.SeedEc.Existence := by
  intro W hw
  obtain ⟨a, b, rfl⟩ : ∃ a b, W = Conjectures.Bsd.SeedEc.shortCurve a b :=
    ⟨W.a₄, W.a₆, by ext <;> simp [Conjectures.Bsd.SeedEc.shortCurve, hw.1, hw.2.1, hw.2.2.1]⟩
  have hd := hw.2.2.2
  change (OAI.NumberTheory.RankCircuits.EC.shortCurve a b).Δ ≠ 0 at hd
  rw [OAI.NumberTheory.RankCircuits.EC.shortCurve_delta] at hd
  change (-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) ≠ 0 at hd
  have nd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := right_ne_zero_of_mul hd
  intro r P h
  rcases r.eq_zero_or_pos with rfl | hp
  · exact OAI.NumberTheory.RankCircuits.EC.Existence.rank_zero_frozen nd
  · exact OAI.NumberTheory.RankCircuits.EC.Existence.frozen_positive nd hp P h
