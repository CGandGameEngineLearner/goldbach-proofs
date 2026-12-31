
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Zeta


/-! # Evaluation on translated tests and rank checks -/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
variable {f : Mat F n → ℂ}

theorem normalized_sum {ι : Type*} (s : Finset ι) (t : Fin n → ℂ)
    (v : ι → Mat F n → ℂ) (h : ∀ i ∈ s, v i ∈ D.schwartz) :
    normalized D t (∑ i ∈ s, v i) = ∑ i ∈ s, normalized D t (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normalized_smul D D.standard_mem 0 t
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, normalized_add D (h i (mem_insert_self _ _))
      (D.schwartz.sum_mem hs), ih hs]

theorem project_value (hf : f ∈ D.schwartz) (t : Fin n → ℂ) :
    normalized D t (D.project f) = ((D.translates f).card : ℂ)⁻¹ *
      ∑ v ∈ D.translates f, normalized D t v := by
  have h : ∀ v ∈ D.translates f, v ∈ D.schwartz := fun _ hv =>
    D.orbit_schwartz hf ((D.mem_translates hf).mp hv)
  rw [Data.project, normalized_smul D (D.schwartz.sum_mem h)]
  exact congrArg _ (normalized_sum D (D.translates f) t id h)

theorem shifted (A : Mat F n) (k : ℤ) :
    ∃ centers : (Mat F n → ℂ) → Mat F n,
      (∀ v ∈ D.translates (D.cell A k), v = D.cell (centers v) k) ∧
      ∀ z u, polynomial D z u (D.cell A k) =
        ((D.translates (D.cell A k)).card : ℂ)⁻¹ *
        ∑ v ∈ D.translates (D.cell A k), offDiagonal D (centers v) k *
          ∏ i, tate D (z i * u) k (centers v i i) := by
  have h (v : Mat F n → ℂ) : ∃ B, v ∈ D.translates (D.cell A k) → v = D.cell B k := by
    by_cases hv : v ∈ D.translates (D.cell A k)
    · obtain ⟨g,hg,j,hj,rfl⟩ := (D.mem_translates (D.cell_mem A k)).mp hv
      exact ⟨_, fun _ => D.pull_cell hg hj A k⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose B hB using h
  refine ⟨B, hB, fun z u => ?_⟩
  rw [polynomial, project_value D (D.cell_mem A k)]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  exact (congrArg (normalized D (parameter z u)) (hB v hv)).trans
    (normalized_cell D (parameter z u) (B v) k)

theorem fourier_shifted (A : Mat F n) (k : ℤ) (z : Fin n → ℂ) (u : ℂ) :
    polynomial D z⁻¹ (dualPoint D.q u)
      (fun Y => (D.q : ℂ) ^ (-k * n ^ 2) * D.ψ (A * Y).trace * D.cell 0 (-k) Y) =
      polynomial D z u (D.cell A k) := by
  rw [← D.fourier_cell, functional_equation D (D.cell_mem A k)]

theorem central_lattice (k : ℤ) (z : Fin n → ℂ) (u : ℂ) :
    polynomial D z u (D.cell 0 k) =
      offDiagonal D 0 k * ∏ i, (z i * u) ^ k := by
  have h : D.spherical (D.cell 0 k) := by
    intro g hg j hj
    rw [D.pull_cell hg hj, mul_zero, zero_mul]
  rw [polynomial, D.project_fixed h, normalized_cell]
  have he : ‖(0 : F)‖ ≤ ‖D.π‖ ^ k := by rw [norm_zero]; exact (D.radius_pos k).le
  simp only [Matrix.zero_apply, tate_inside D _ _ _ he, parameter]

theorem tate_actual (D₁ : Data F 1) (b z u : ℂ) (hb : b ≠ 0) (h : ‖z * u‖ < 1) :
    zeta D₁ b (fun _ => z) u D₁.standard = (1 - z * u)⁻¹ :=
  (standard_series D₁ hb (z := fun _ => z) (u := u) (fun _ => h)).tsum_eq.trans
    (principal_one z u)

theorem actual_two (D₂ : Data F 2) {b u : ℂ} (hb : b ≠ 0)
    (z : Fin 2 → ℂ) (h : ∀ i, ‖z i * u‖ < 1) :
    zeta D₂ b z u D₂.standard = ((1 - z 0 * u) * (1 - z 1 * u))⁻¹ :=
  (standard_series D₂ hb h).tsum_eq.trans (principal_two z u)

theorem actual_three (D₃ : Data F 3) {b u : ℂ} (hb : b ≠ 0)
    (z : Fin 3 → ℂ) (h : ∀ i, ‖z i * u‖ < 1) :
    zeta D₃ b z u D₃.standard =
      ((1 - z 0 * u) * (1 - z 1 * u) * (1 - z 2 * u))⁻¹ :=
  (standard_series D₃ hb h).tsum_eq.trans (principal_three z u)
end LanglandsAutomorphic.GodementJacquetCS.GJ
