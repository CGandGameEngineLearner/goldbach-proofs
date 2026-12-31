
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Examples


/-! # Explicit nonstandard tests, including Tate's displaced unit ball -/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
theorem rank_one_cell (P : Data F 1) (A : Mat F 1) (k : ℤ) (z u : ℂ) :
    polynomial P (fun _ => z) u (P.cell A k) = tate P (z * u) k (A 0 0) := by
  have hf := P.cell_mem A k
  have he (v) (hv : v ∈ P.translates (P.cell A k)) :
      normalized P (parameter (fun _ => z) u) v = tate P (z * u) k (A 0 0) := by
    obtain ⟨g,hg,j,hj,rfl⟩ := (P.mem_translates hf).mp hv
    let B := g⁻¹.val * A * j⁻¹.val
    have hb (r : ℤ) : ‖B 0 0‖ ≤ ‖P.π‖ ^ r ↔ ‖A 0 0‖ ≤ ‖P.π‖ ^ r := by
      have h := P.K_stable (P.K.inv_mem hg) (P.K.inv_mem hj) A r
      simpa only [Data.lattice, Data.box, Set.mem_ofPred_eq, Fin.forall_fin_one] using h
    rw [P.pull_cell hg hj, normalized_cell]
    have hh : diagonalBall P k (B 0 0) = diagonalBall P k (A 0 0) := by
      funext i
      simp only [diagonalBall, hb]
    have h' : shell1 P k (B 0 0) = shell1 P k (A 0 0) := by
      funext i
      simp only [shell1, hh]
    simp only [offDiagonal, Fin.prod_univ_one, ↓reduceIte, one_mul, parameter]
    exact congrArg (fun s => ∑' i, (z * u) ^ i * jump s i) h'
  rw [polynomial, project_value P hf, sum_congr rfl he, sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ (P.card_translates_ne hf)]

theorem displaced_unit (P : Data F 1) (z u : ℂ) (ht : z * u ≠ 0) :
    polynomial P (fun _ => z) u (P.cell 1 1) =
      (1 - z * u) * ((P.q : ℂ)⁻¹ / (1 - (P.q : ℂ)⁻¹)) := by
  rw [rank_one_cell]
  have h (j : ℤ) : ‖(1 : Mat F 1) 0 0‖ ≤ ‖P.π‖ ^ j ↔ j ≤ 0 := by
    simpa using (zpow_right_strictAnti₀ P.π_pos P.π_lt).le_iff_ge (a := 0) (b := j)
  rw [tate_outside P ht (show (0 : ℤ) < 1 by decide) h]
  simp

theorem level_two (P : Data F 2) (z : Fin 2 → ℂ) (u : ℂ) :
    polynomial P z u (P.cell 0 1) = (P.q : ℂ)⁻¹ * (z 0 * u * (z 1 * u)) := by
  rw [central_lattice]
  simp +decide [offDiagonal, Fin.prod_univ_two]

theorem level_three (P : Data F 3) (z : Fin 3 → ℂ) (u : ℂ) :
    polynomial P z u (P.cell 0 1) =
      ((P.q : ℂ)⁻¹)^3 * (z 0 * u * (z 1 * u) * (z 2 * u)) := by
  rw [central_lattice]
  simp +decide [offDiagonal, Fin.prod_univ_three]
  left
  ring
end LanglandsAutomorphic.GodementJacquetCS.GJ
