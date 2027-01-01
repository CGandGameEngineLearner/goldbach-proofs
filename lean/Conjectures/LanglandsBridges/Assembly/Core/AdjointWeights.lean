import Conjectures.LanglandsBridges.Assembly.Core.TraceTest
noncomputable section
namespace LiuAssembly.ProperLevi
variable {X W k : Type} [CommGroup X] [Group W] [Fintype W] [Field k] {d : ℕ}
  (σ : W →* MulAut X) (μ : Fin d → X) (C : Matrix (Fin d) (Fin d) ℂ)

def weightMatrix (t : X →* ℂˣ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => (t (μ i) : ℂ)) * C

def diagonalAverage : MonoidAlgebra ℂ X :=
  (Fintype.card W : ℂ)⁻¹ • ∑ w : W, ∑ i, MonoidAlgebra.single (σ w (μ i)) (C i i)

theorem symmetric_average : Symmetric σ (diagonalAverage σ μ C) := by
  intro g
  unfold diagonalAverage
  rw [map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro w
  simp [map_sum,map_mul,MulAut.mul_apply]

def OrbitMatch (ι : k →+* ℂ) (A : Matrix (Fin d) (Fin d) k) (t : X →* ℂˣ) : Prop :=
  ∀ w : W, ∃ R : (Matrix (Fin d) (Fin d) ℂ)ˣ,
    IsNilpotent (A.map ι - R.val * weightMatrix μ C (t.comp (σ w).toMonoidHom) * (R⁻¹).val)

theorem evaluate_average (ι : k →+* ℂ) (A : Matrix (Fin d) (Fin d) k) (t : X →* ℂˣ)
    (h : OrbitMatch σ μ C ι A t) :
    value t (diagonalAverage σ μ C) = ι A.trace := by
  have e (w : W) :
      ∑ i, value t (MonoidAlgebra.single (σ w (μ i)) (C i i)) = ι A.trace := by
    obtain ⟨R,hr⟩ := h w
    have he := (Matrix.isNilpotent_trace_of_isNilpotent hr).eq_zero
    rw [Matrix.trace_sub,sub_eq_zero,Matrix.trace_mul_cycle,
      show (R⁻¹).val * R.val = 1 from R.inv_val,one_mul] at he
    have ht : (A.map ι).trace = ι A.trace := by simp [Matrix.trace]
    rw [← ht,he]
    simp [weightMatrix,Matrix.trace,Matrix.diagonal_mul,value, mul_comm]
  unfold diagonalAverage
  rw [map_smul,map_sum,smul_eq_mul]
  simp_rw [map_sum,e]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.evaluate_average
