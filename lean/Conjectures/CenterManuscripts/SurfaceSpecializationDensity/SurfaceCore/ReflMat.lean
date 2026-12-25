import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflFilt

/-!
The three reflection matrices of Lemma reflection24, word matrices, the three generators
`(S2 S3)^2, (S3 S1)^2, (S1 S2)^2` with leading terms `2 A J1, 2 B J2, 2 C J3`, the brackets of
the infinitesimal rotations, and evaluation on the `A`-axis.
Letters: `X 0 = A`, `X 1 = B`, `X 2 = C`.
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

/-- The reflections `S_1, S_2, S_3` (indices 0,1,2). -/
def Smat : Fin 3 → M3
  | 0 => !![-1, X 2, X 1; 0, 1, 0; 0, 0, 1]
  | 1 => !![1, 0, 0; X 2, -1, X 0; 0, 0, 1]
  | 2 => !![1, 0, 0; 0, 1, 0; X 1, X 0, -1]

theorem Smat_sq (i : Fin 3) : Smat i * Smat i = 1 := by
  fin_cases i <;>
  · refine Matrix.ext (fun a b => ?_)
    fin_cases a <;> fin_cases b <;>
      simp [Smat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

/-- Matrix of a word, the last letter acting first. -/
def wmat (w : List (Fin 3)) : M3 := (w.map Smat).prod

@[simp] theorem wmat_nil : wmat [] = 1 := rfl

@[simp] theorem wmat_cons (i : Fin 3) (w : List (Fin 3)) : wmat (i :: w) = Smat i * wmat w := by
  simp [wmat]

theorem wmat_append (u v : List (Fin 3)) : wmat (u ++ v) = wmat u * wmat v := by
  simp [wmat, List.prod_append]

theorem wmat_mul_reverse (w : List (Fin 3)) : wmat w * wmat w.reverse = 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.reverse_cons, wmat_append, wmat_cons]
    calc Smat i * wmat w * (wmat w.reverse * wmat [i])
        = Smat i * (wmat w * wmat w.reverse) * wmat [i] := by noncomm_ring
      _ = 1 := by rw [ih, mul_one]; simp [Smat_sq]

theorem wmat_reverse_mul (w : List (Fin 3)) : wmat w.reverse * wmat w = 1 := by
  have := wmat_mul_reverse w.reverse
  rwa [List.reverse_reverse] at this

/-- The group commutator word `u v u^-1 v^-1`. -/
def cword (u v : List (Fin 3)) : List (Fin 3) := u ++ v ++ u.reverse ++ v.reverse

theorem wmat_cword (u v : List (Fin 3)) :
    wmat (cword u v) = wmat u * wmat v * wmat u.reverse * wmat v.reverse := by
  simp [cword, wmat_append, mul_assoc]

/-- Infinitesimal rotations `J_1, J_2, J_3` (planes 23, 31, 12). -/
def Jm : Fin 3 → M3
  | 0 => !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  | 1 => !![0, 0, -1; 0, 0, 0; 1, 0, 0]
  | 2 => !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- Generator words `(S2 S3)^2, (S3 S1)^2, (S1 S2)^2`. -/
def gen : Fin 3 → List (Fin 3)
  | 0 => [1, 2, 1, 2]
  | 1 => [2, 0, 2, 0]
  | 2 => [0, 1, 0, 1]

theorem mlow_two_of (M : M3) (R : Fin 3 → Fin 3 → M3)
    (h : M = ∑ i, ∑ j, (X i * X j : P3) • R i j) : mlow 2 M := by
  rw [h]
  intro a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine low_sum _ _ (fun i _ => low_sum _ _ (fun j _ => ?_))
  have := low_mul (low_mul (low_X i) (low_X j)) (low_zero_left (R i j a b))
  simpa using this

theorem lead_gen (i : Fin 3) : Lead 1 (wmat (gen i)) ((2 * X i : P3) • Jm i) := by
  refine ⟨?_, ?_⟩
  · intro a b
    have := low_mul (low_zero_left (2 : P3)) (low_mul (low_X i) (low_zero_left (Jm i a b)))
    simpa [mul_assoc] using this
  · fin_cases i
    · refine mlow_two_of _ (![![!![0, 0, 0; (X 0)*(X 1) + (X 2), (X 0)^2 - 3, -(X 0); (X 1), (X 0), -1], !![0, 0, 0; -1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 1, 0, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0]]]) ?_
      refine Matrix.ext (fun a b => ?_)
      fin_cases a <;> fin_cases b <;>
        simp [gen, wmat, Smat, Jm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
          Fin.sum_univ_succ] <;> ring
    · refine mlow_two_of _ (![![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, (X 1), 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![-1, (X 2), (X 1); 0, 0, 0; -(X 1), (X 1)*(X 2), (X 1)^2 - 3], !![0, 0, 0; 0, 0, 0; 0, -1, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0]]]) ?_
      refine Matrix.ext (fun a b => ?_)
      fin_cases a <;> fin_cases b <;>
        simp [gen, wmat, Smat, Jm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
          Fin.sum_univ_succ] <;> ring
    · refine mlow_two_of _ (![![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, (X 2)^2 - 1; 0, 0, (X 2); 0, 0, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, (X 2); 0, 0, 1; 0, 0, 0]],
          ![!![0, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 0], !![(X 2)^2 - 3, -(X 2), 0; (X 2), -1, 0; 0, 0, 0]]]) ?_
      refine Matrix.ext (fun a b => ?_)
      fin_cases a <;> fin_cases b <;>
        simp [gen, wmat, Smat, Jm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
          Fin.sum_univ_succ] <;> ring

end

end SurfaceCore
