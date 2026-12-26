import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeGcdLcm : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∀ i, Nat.gcd (e i).natAbs (f i).natAbs = max (e i).natAbs (f i).natAbs ∧ Nat.lcm (e i).natAbs (f i).natAbs = min (e i).natAbs (f i).natAbs ∧ Nat.gcd (e i).natAbs (f i).natAbs + Nat.lcm (e i).natAbs (f i).natAbs = (e i).natAbs + (f i).natAbs ∧ Nat.gcd (e i).natAbs (f i).natAbs * Nat.lcm (e i).natAbs (f i).natAbs = (e i * f i).natAbs) ∧ (∑ i, Nat.gcd (e i).natAbs (f i).natAbs) + (∑ i, Nat.lcm (e i).natAbs (f i).natAbs) = (∑ i, (e i).natAbs) + (∑ i, (f i).natAbs))) := by
  intro u e f he hf
  have h (i : Fin u.d) : Nat.gcd (e i).natAbs (f i).natAbs = max (e i).natAbs (f i).natAbs ∧ Nat.lcm (e i).natAbs (f i).natAbs = min (e i).natAbs (f i).natAbs ∧ Nat.gcd (e i).natAbs (f i).natAbs + Nat.lcm (e i).natAbs (f i).natAbs = (e i).natAbs + (f i).natAbs ∧ Nat.gcd (e i).natAbs (f i).natAbs * Nat.lcm (e i).natAbs (f i).natAbs = (e i * f i).natAbs := by
    have a := abs_le.mp (he.1 i)
    have b := abs_le.mp (hf.1 i)
    have hx : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
    have hy : f i = -1 ∨ f i = 0 ∨ f i = 1 := by omega
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> rw [hx,hy] <;> decide
  refine ⟨h, ?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2.1
