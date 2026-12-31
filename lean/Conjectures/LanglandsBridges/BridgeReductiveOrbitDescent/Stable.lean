import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.DX

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ] {n m : ℕ}

private theorem double_X (A B : Mat k n) (i : IX n) :
    eval (mat 1) (DX A (DX B (X i))) = (A*B) i.1 i.2 := by
  rw [DX_X, map_sum, map_sum]
  simp [DX_mul, DX_C, eval_DX, pd_X, mat, Matrix.mul_apply]

private theorem bracketAux (A B : Mat k n) (p : MvPolynomial (IX n) k) :
    eval (mat 1) (DX A (DX B p)) - eval (mat 1) (DX B (DX A p)) =
      eval (mat 1) (DX (A*B-B*A) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [DX_C]
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]
    ring
  | mul_X p i h =>
    simp only [DX_mul, map_add, map_mul, double_X]
    rw [← h]
    have h1 (Y : Mat k n) : eval (mat 1) (DX Y (X i)) = Y i.1 i.2 := by
      rw [eval_DX, pd_X, one_mul]
      rfl
    simp only [h1, Matrix.sub_apply]
    ring

theorem bracket (H : Subgroup (Mat k n)ˣ) (A : Mat k n) (ha : A ∈ alg H)
    (B : Mat k n) (hb : B ∈ alg H) : A*B - B*A ∈ alg H := by
  intro p hp
  have h1 : mat (1 : Mat k n) ∈ pts H := ⟨1, rfl⟩
  have h := bracketAux A B p
  rw [DX_Van ha _ (DX_Van hb _ hp) _ h1, DX_Van hb _ (DX_Van ha _ hp) _ h1,
    sub_zero, eval_DX, one_mul] at h
  exact h.symm

def mpoly (l r : Mat k n) (i : IX n) : MvPolynomial (IX n) k :=
  ∑ z, (∑ y, C (l i.1 y) * X (y,z)) * C (r z i.2)

theorem emat (l r x : Mat k n) :
    (fun i => eval (mat x) (mpoly l r i)) = mat (l*x*r) := by
  funext i
  simp [mpoly, mat, Matrix.mul_apply]

theorem dmat (l r x v : Mat k n) :
    (fun i => pd (mpoly l r i) (mat x) (mat v)) = mat (l*v*r) := by
  funext i
  simp [mpoly, mat, pd_sum, pd_mul, pd_C, pd_X, Matrix.mul_apply]

theorem invar (H : Subgroup (Mat k n)ˣ) (g : H) (A : Mat k n) (ha : A ∈ alg H) :
    g.val.val * A * (↑(g.val⁻¹) : Mat k n) ∈ alg H := by
  have h := trans (S := pts H) (T := pts H) (x := mat 1) (v := mat A)
    (mpoly g.val.val (↑(g.val⁻¹) : Mat k n))
    (by rintro _ ⟨u,rfl⟩; rw [emat]; exact ⟨g*u*g⁻¹,rfl⟩) ha
  rw [emat, dmat, mul_one, Units.mul_inv] at h
  exact h

theorem rightTan (H : Subgroup (Mat k n)ˣ) (g : H) (V : Mat k n)
    (h : Tang (pts H) (mat g.val.val) (mat V)) :
    V * (↑(g.val⁻¹) : Mat k n) ∈ alg H := by
  have h' := trans (S := pts H) (T := pts H) (x := mat g.val.val) (v := mat V)
    (mpoly 1 (↑(g.val⁻¹) : Mat k n))
    (by rintro _ ⟨u,rfl⟩; rw [emat, one_mul]; exact ⟨u*g⁻¹,rfl⟩) h
  rw [emat, dmat, one_mul, one_mul, Units.mul_inv] at h'
  exact h'

end ODesc
