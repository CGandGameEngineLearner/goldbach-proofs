import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgePrime : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.Prime ((e i).natAbs + 2) ∧ (Nat.Prime ((e i).natAbs + 1) ↔ e i ≠ 0)) ∧ (∑ i, ((e i).natAbs + 2)) = 2 * u.d + (∑ i, (e i).natAbs))) := by
  intro u e h
  have pt : (∀ i, Nat.Prime ((e i).natAbs + 2) ∧ (Nat.Prime ((e i).natAbs + 1) ↔ e i ≠ 0)) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨pt,?_⟩
  simp [Finset.sum_add_distrib,add_comm,mul_comm]
