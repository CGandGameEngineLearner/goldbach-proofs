
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Calculations
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Section


/-! # Tests of nontrivial level against the spherical coefficient -/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
open Data

theorem ramified {f : Mat F n → ℂ} (hf : f ∈ D.schwartz)
    {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K)
    {c : ℂ} (hc : c ≠ 1) (he : pull g h f = c • f) (z : Fin n → ℂ) (u : ℂ) :
    polynomial D z u f = 0 ∧ polynomial D z⁻¹ (dualPoint D.q u) (D.fourier f) = 0 := by
  rw [functional_equation D hf, and_self]
  have hp := D.project_pull hg hh f
  rw [he, D.project_smul c hf] at hp
  have ht : c * polynomial D z u f = polynomial D z u f := by
    rw [polynomial, ← normalized_smul D (D.project_mem hf) c, hp]
  exact eq_zero_of_mul_eq_self_left hc ht

def contrast (A B : Mat F n) (k : ℤ) := D.cell A k + (-1 : ℂ) • D.cell B k

omit [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] [IsUltrametricDist F] in
theorem contrast_mem (A B : Mat F n) (k : ℤ) : contrast D A B k ∈ D.schwartz :=
  D.schwartz.add_mem (D.cell_mem _ _) (D.schwartz.smul_mem _ (D.cell_mem _ _))

theorem contrast_fourier (A B : Mat F n) (k : ℤ) (Y : Mat F n) :
    D.fourier (contrast D A B k) Y = (D.q : ℂ) ^ (-k * n ^ 2) *
      (D.ψ (A * Y).trace - D.ψ (B * Y).trace) * D.cell 0 (-k) Y := by
  rw [contrast, D.fourier_add (D.cell_mem _ _) (D.schwartz.smul_mem _ (D.cell_mem _ _)),
    D.fourier_smul, D.fourier_cell, D.fourier_cell, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem contrast_value (A : Mat F n) (k : ℤ) {g h : GroupMat F n}
    (hg : g ∈ D.K) (hh : h ∈ D.K) (z : Fin n → ℂ) (u : ℂ) :
    polynomial D z u (contrast D A (g⁻¹.val * A * h⁻¹.val) k) = 0 := by
  have he := D.project_pull hg hh (D.cell A k)
  rw [D.pull_cell hg hh A k] at he
  rw [polynomial, contrast,
    D.project_add (D.cell_mem _ _) (D.schwartz.smul_mem _ (D.cell_mem _ _)),
    D.project_smul _ (D.cell_mem _ _), he, neg_one_smul, add_neg_cancel]
  simpa using normalized_smul D D.standard_mem 0 (parameter z u)

omit [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] [IsUltrametricDist F] in
theorem contrast_nonzero {A B : Mat F n} {k : ℤ} (h : A - B ∉ D.lattice k) :
    contrast D A B k A = 1 := by
  classical
  unfold Data.lattice at h
  simp only [contrast, Pi.add_apply, Pi.smul_apply, Data.cell, D.tile_eq, sub_self,
    ite_eq_left (D.mem_box_zero _), ite_eq_right h, smul_zero, add_zero]

end LanglandsAutomorphic.GodementJacquetCS.GJ
