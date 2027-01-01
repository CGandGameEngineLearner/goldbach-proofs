import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Common
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.ModelPrime

namespace TSModel
open TS Polynomial

variable {R : Type} [Field R]

def cp (x y : M R) (z : Z) := if z.1 then x z.2.1 z.2.2 else y z.2.1 z.2.2

def GLpin (a : Fin 2 → ℤ) (A : M R) :=
  A ≠ 0 ∧ (∀ i j, A i j ≠ 0 → w i - w j = a) ∧
  ∀ f : MvPolynomial Z R, (∀ x ∈ (⊤ : Subgroup (M R)ˣ), MvPolynomial.eval (point x) f = 0) →
    (MvPolynomial.eval₂ (C : R →+* R[X])
      (fun i => C (cp (1 : M R) 1 i) + X * C (cp A (-A) i)) f).coeff 1 = 0

theorem pin_of_square [Infinite R] (a : Fin 2 → ℤ) (A : M R) (hn : A ≠ 0)
    (hw : ∀ i j, A i j ≠ 0 → w i - w j = a) (h : A * A = 0) : GLpin a A := by
  refine ⟨hn,hw,?_⟩
  intro f hf
  let v : Z → R[X] := fun i => C (cp (1 : M R) 1 i) + X * C (cp A (-A) i)
  suffices H : MvPolynomial.eval₂ (C : R →+* R[X]) v f = 0 by
    change (MvPolynomial.eval₂ (C : R →+* R[X]) v f).coeff 1 = 0
    rw [H,coeff_zero]
  apply Polynomial.funext
  intro c
  have h2 : (c • A) * (c • A) = 0 := by rw [Matrix.smul_mul,Matrix.mul_smul,h,smul_zero,smul_zero]
  let g : (M R)ˣ := ⟨1 + c • A, 1 - c • A,
    by rw [add_mul,one_mul,mul_sub,mul_one,h2,sub_zero,sub_add_cancel],
    by rw [sub_mul,one_mul,mul_add,mul_one,h2,add_zero]; abel⟩
  have hv : (fun i => evalRingHom c (v i)) = point g := by
    funext i
    rcases i with ⟨(_|_),i,j⟩ <;> simp [v,g,cp,point,sub_eq_add_neg] <;> exact mul_comm _ _
  have hc : (evalRingHom c).comp (C : R →+* R[X]) = RingHom.id R := by
    ext u
    simp
  rw [eval_zero]
  change evalRingHom c (MvPolynomial.eval₂ _ v f) = _
  rw [MvPolynomial.hom_eval₂,hc,hv,MvPolynomial.eval₂_id]
  exact hf g (Subgroup.mem_top _)

theorem pin_d [Infinite R] : GLpin d (!![(0:R),1;0,0]) := by
  apply pin_of_square
  · intro h
    have hh := congrArg (fun A : M R => A 0 1) h
    simp at hh
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    funext z
    fin_cases z <;> simp [d,w]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem pin_nd [Infinite R] : GLpin (-d) (!![(0:R),0;1,0]) := by
  apply pin_of_square
  · intro h
    have hh := congrArg (fun A : M R => A 1 0) h
    simp at hh
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    funext z
    fin_cases z <;> simp [d,w]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem root_shape (a : Fin 2 → ℤ) (ha : a ≠ 0) (A : M R) (hA : GLpin a A) :
    a = d ∨ a = -d := by
  have h : ∃ i j, A i j ≠ 0 := by
    by_contra! hh
    exact hA.1 (Matrix.ext hh)
  obtain ⟨i,j,hij⟩ := h
  rw [← hA.2.1 i j hij] at ha ⊢
  fin_cases i <;> fin_cases j
  · exact (ha (sub_self _)).elim
  · left
    funext z
    fin_cases z <;> simp [d,w]
  · right
    funext z
    fin_cases z <;> simp [d,w]
  · exact (ha (sub_self _)).elim

end TSModel
