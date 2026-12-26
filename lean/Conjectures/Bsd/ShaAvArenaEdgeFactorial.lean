import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeFactorial : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((Nat.factorial (e i + 2).toNat : ℕ) : ℝ) = 2 + 5 * (e i : ℝ) / 2 + 3 * (e i : ℝ) ^ 2 / 2) ∧ (∑ i, ((Nat.factorial (e i + 2).toNat : ℕ) : ℝ)) = 2 * (u.d : ℝ) + 5 * (∑ i, (e i : ℝ)) / 2 + 3 * (∑ i, (e i : ℝ) ^ 2) / 2) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, ((Nat.factorial (e i + 2).toNat : ℕ) : ℝ) =
      2 + 5 * (e i : ℝ) / 2 + 3 * (e i : ℝ) ^ 2 / 2 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num [Nat.factorial]
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, ((Nat.factorial (e i + 2).toNat : ℕ) : ℝ)) =
      ∑ i, (2 + 5 * (e i : ℝ) / 2 + 3 * (e i : ℝ) ^ 2 / 2) :=
    Finset.sum_congr rfl (fun i _ => hpoint i)
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin u.d, (2 : ℝ)) = 2 * (u.d : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have h2 : (∑ i, 5 * (e i : ℝ) / 2) = 5 * (∑ i, (e i : ℝ)) / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have h3 : (∑ i, 3 * (e i : ℝ) ^ 2 / 2) = 3 * (∑ i, (e i : ℝ) ^ 2) / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [h1, h2, h3]
