import Conjectures.EdgePublic.FerroTwoRootClustering.Base
import Conjectures.QuantumProblems.BmvWordLower.GoldenThompsonDoubling

noncomputable section
namespace FTOD.Two
open Matrix NormedSpace Equiv Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker

namespace Golden
open Conjectures.QuantumProblems.BmvWordLower

variable {n : Type} [Fintype n] [DecidableEq n]

def send (n : Type) [Fintype n] [DecidableEq n] :
    FSM.Mat n →ₐ[ℝ] Mat (Fintype.card n) :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp
    (Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin n)).toAlgHom

lemma send_herm {A : FSM.Mat n} (ha : Aᵀ = A) :
    (send n A).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [conjTranspose_apply]
  change star ((A ((Fintype.equivFin n).symm j) ((Fintype.equivFin n).symm i) : ℝ) : ℂ) =
    ((A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm j) : ℝ) : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal,← Matrix.transpose_apply (M:=A),ha]

lemma send_trace (A : FSM.Mat n) : (trace (send n A)).re = trace A := by
  rw [Matrix.trace,Complex.re_sum]
  exact (Fintype.equivFin n).symm.sum_comp (fun i => A i i)

lemma send_exp (A : FSM.Mat n) : send n (exp A) = exp (send n A) := by
  let _ : NormedAlgebra ℚ (FSM.Mat n) := .restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (send n) (send n).toLinearMap.continuous_of_finiteDimensional A

lemma golden {A B : FSM.Mat n} (ha : Aᵀ = A) (hb : Bᵀ = B) :
    trace (exp (A+B)) ≤ trace (exp A * exp B) := by
  have h := golden_thompson_multi (send_herm ha) (send_herm hb) 1 le_rfl
  rw [cfc_exp_eq_exp ((send_herm ha).add (send_herm hb)),Nat.cast_one,inv_one,one_smul,
    one_smul,pow_one,← map_add,← send_exp,← send_exp,← send_exp,← map_mul,send_trace,
    send_trace] at h
  exact h

end Golden

end FTOD.Two
end
