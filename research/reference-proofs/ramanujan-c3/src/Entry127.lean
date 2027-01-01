import Satake127
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
abbrev A (m : ℕ) := End ℂ (Fin m → ℂ)
variable {m n : ℕ} (i j : Fin n) (z : ℂ)

def entry (a b : Fin m) : A m →ₗ[ℂ] ℂ :=
  { toFun := fun f => f (Pi.single b 1) a
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

def mat (m : ℕ) (t : Bool) : Matrix (Fin m) (Fin m) (TuplePolynomial (A m) n) :=
  Matrix.of fun a b => X (i,t,entry a b)

theorem det_eval (x : Fin n → (A m)ˣ) :
    tupleEval (((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det) x =
    LinearMap.det (z • (x j).val - (x i).val) * LinearMap.det ((x j)⁻¹).val := by
  unfold tupleEval
  rw [map_mul,RingHom.map_det,RingHom.map_det,← LinearMap.det_toMatrix',← LinearMap.det_toMatrix']
  congr 2 <;> ext a b <;>
    simp [RingHom.mapMatrix_apply,mat,entry,LinearMap.toMatrix'_apply]

#print axioms det_eval
