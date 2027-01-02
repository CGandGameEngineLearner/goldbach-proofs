import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeGeneratedRoute
namespace LiuGlobalTransfer.Prime.Torus
open ICv Parabolic.Hull
set_option maxHeartbeats 5000000
variable {r : ℕ} {B : Type} [Field B]

def weight : Fin (r+1) → Fin r → ℤ :=
  Fin.cons 0 (fun i j => if j = i then 1 else 0)
theorem spans (x : Fin r → ℤ) : ∃ e : Fin (r+1) → ℤ, ∀ j,
    x j = ∑ i, e i * weight i j := by
  refine ⟨Fin.cons 0 x,fun j => ?_⟩
  rw [Fin.sum_univ_succ]
  simp [weight]

def diag (t : Fin r → Bˣ) : Fin (r+1) → B :=
  Fin.cons 1 (fun i => (t i).val)

theorem diag_apply (t : Fin r → Bˣ) (i : Fin (r+1)) :
    diag t i = (∏ j, t j ^ weight i j).val := by
  cases i using Fin.cases with
  | zero => simp [diag,weight]
  | succ k => simp [diag,weight,ite_apply]

theorem dmul (t u : Fin r → Bˣ) :
    Matrix.diagonal (diag t) * Matrix.diagonal (diag u) = Matrix.diagonal (diag (t*u)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [diag]

theorem done : Matrix.diagonal (diag (1 : Fin r → Bˣ)) = 1 := by
  have e : diag (1 : Fin r → Bˣ) = fun _ => 1 := by
    funext i
    cases i using Fin.cases <;> simp [diag]
  rw [e,Matrix.diagonal_one]

noncomputable def embed : (Fin r → Bˣ) →* U (r+1) B where
  toFun t := ⟨Matrix.diagonal (diag t), Matrix.diagonal (diag t⁻¹),
    by rw [dmul,mul_inv_cancel,done],by rw [dmul,inv_mul_cancel,done]⟩
  map_one' := Units.ext done
  map_mul' t u := Units.ext (dmul t u).symm

theorem val (t : Fin r → Bˣ) : (embed t).val =
    Matrix.diagonal (fun i => (∏ j, t j ^ weight i j).val) :=
  congrArg Matrix.diagonal (funext (diag_apply t))
theorem off (t : Fin r → Bˣ) (i j : Fin (r+1)) (ne : i ≠ j) :
    (embed t).val i j = 0 := Matrix.diagonal_apply_ne _ ne
theorem first (t : Fin r → Bˣ) : (embed t).val 0 0 = 1 := by
  change Matrix.diagonal (diag t) 0 0 = 1
  simp [diag]
#print axioms spans
#print axioms val
end LiuGlobalTransfer.Prime.Torus
