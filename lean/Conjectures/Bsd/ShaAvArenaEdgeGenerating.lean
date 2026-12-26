import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeGenerating : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∏ i, (2 : ℝ) ^ (e i)) = (2 : ℝ) ^ (∑ i, e i) ∧ (∏ i, (3 : ℝ) ^ (e i)) = (3 : ℝ) ^ (∑ i, e i) ∧ (∏ i, ((2 : ℝ) ^ (e i) * (3 : ℝ) ^ (e i))) = (6 : ℝ) ^ (∑ i, e i)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hgen : ∀ (s : Finset (Fin u.d)) (x : ℝ), x ≠ 0 →
      ∏ i ∈ s, x ^ (e i) = x ^ (∑ i ∈ s, e i) := by
    intro s
    induction s using Finset.induction with
    | empty => intro x hx; simp
    | insert a s ha ih =>
      intro x hx
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hx, ih x hx]
  have h2 := hgen Finset.univ (2 : ℝ) (by norm_num)
  have h3 := hgen Finset.univ (3 : ℝ) (by norm_num)
  have h6 : (∏ i, ((2 : ℝ) ^ (e i) * (3 : ℝ) ^ (e i))) =
      ∏ i, (6 : ℝ) ^ (e i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_zpow]
    norm_num
  refine ⟨h2, h3, ?_⟩
  rw [h6]
  exact hgen Finset.univ (6 : ℝ) (by norm_num)
