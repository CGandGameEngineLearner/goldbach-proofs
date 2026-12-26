import Mathlib
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyInequality

/- Apply the verified Erdős–Turán inequality to repeated points. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace DWA

def gap (u x : ℝ) : ℝ := (if Int.fract x < u then 1 else 0) - u

def wave (h : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ))

def UnitEstimate (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : ℕ), 1 ≤ H → ∀ (x : ι → ℝ) (u : ℝ), 0 ≤ u → u ≤ 1 →
    |∑ i, gap u (x i)| ≤ C * (((∑ _ : ι, (1:ℝ)) / ((H:ℝ)+1)) +
      ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * ‖∑ i, wave h (x i)‖)

private theorem clear_denominators {N H : ℕ} {u C : ℝ} (hN : 1 ≤ N)
    (x : Fin N → ℝ)
    (he : |(∑ i, if Int.fract (x i) < u then (1:ℝ) else 0) / (N:ℝ) - u| ≤
      C * (1 / ((H:ℝ)+1) + ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * (‖∑ i, wave h (x i)‖ / N))) :
    |∑ i, gap u (x i)| ≤ C * (((∑ _ : Fin N, (1:ℝ)) / ((H:ℝ)+1)) +
      ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * ‖∑ i, wave h (x i)‖) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : ∑ i, gap u (x i) =
      ((∑ i, if Int.fract (x i) < u then (1:ℝ) else 0) / N - u) * N := by
    unfold gap
    rw [Finset.sum_sub_distrib, sub_mul, div_mul_cancel₀ _ hp.ne']
    simp [mul_comm]
  rw [hg, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
  rw [mul_assoc C, add_mul, Finset.sum_mul]
  have hq (h : ℕ) : 1 / (h:ℝ) * (‖∑ i, wave h (x i)‖ / N) * N =
      1 / (h:ℝ) * ‖∑ i, wave h (x i)‖ := by
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
  simp only [hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact le_of_eq (by ring)

theorem unit_estimate : ∃ C : ℝ, 0 < C ∧ UnitEstimate C := by
  obtain ⟨C,hC,et⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyInequality
  refine ⟨C,hC,?_⟩
  intro ι _ H hH x u hu hu1
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  have hall : |∑ i : Fin N, gap u (x (e i))| ≤
      C * (((∑ _ : Fin N, (1:ℝ)) / ((H:ℝ)+1)) +
        ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * ‖∑ i : Fin N, wave h (x (e i))‖) := by
    by_cases hn : 1 ≤ N
    · apply clear_denominators hn (fun i => x (e i))
      have he := et N H (fun i => x (e i)) 0 u hn hH le_rfl hu hu1
      simpa only [Finset.natCast_card_filter, Int.fract_nonneg, true_and, sub_zero, wave] using! he
    · have hz : N = 0 := by omega
      have : IsEmpty (Fin N) := by rw [hz]; infer_instance
      simp
  have eg := Equiv.sum_comp e (fun i => gap u (x i))
  have ew (h : ℕ) := Equiv.sum_comp e (fun i => wave h (x i))
  have ec := Equiv.sum_comp e (fun _ => (1:ℝ))
  simpa only [eg, ew, ec] using hall

end DWA
end
