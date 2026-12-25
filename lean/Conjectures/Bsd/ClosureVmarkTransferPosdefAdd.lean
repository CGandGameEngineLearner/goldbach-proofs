import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPosdefAdd : (∀ {s : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}, A.PosDefOn s → (∀ x : Conjectures.Bsd.SeedC03.QCol ℕ, Conjectures.Bsd.SeedC03.QMat.Rows x s → 0 ≤ B.quad x) → (A + B).PosDefOn s) := by
  intro s A B hA hB x hx hx0
  show 0 < (A + B).quad x
  rw [Conjectures.Bsd.SeedC03.HMat.add_quad]
  exact add_pos_of_pos_of_nonneg (hA hx hx0) (hB x hx)
