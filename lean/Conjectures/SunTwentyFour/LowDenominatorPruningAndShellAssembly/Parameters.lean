import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.NormPolynomial
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Family

open Polynomial Finset
noncomputable section
namespace SunLow
variable {K : Type} [Field K] {d : ℕ}

abbrev BoxCoeffs (K : Type) (d : ℕ) := Fin 4 → Fin (d+59) → K

def rowPoly (v : BoxCoeffs K d) (j : Fin 4) : K[X] :=
  ∑ i : Fin (d+59), C (v j i) * X^i.val

def pA (f : K[X]) (v : BoxCoeffs K d) : K[X] :=
  X^(d+64) + (1 - (X^(d+64) % f) + f*rowPoly v 2)
def pB (f : K[X]) (ell : K) (v : BoxCoeffs K d) : K[X] := C ell + f*rowPoly v 3
def pointNorm (f : K[X]) (ell : K) (v : BoxCoeffs K d) :=
  normPoly f (pA f v) (pB f ell v) (rowPoly v 0) (rowPoly v 1)

lemma rowDegree (v : BoxCoeffs K d) (j : Fin 4) :
    (rowPoly v j).natDegree ≤ d+58 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))

lemma leadingDegree {f : K[X]} (hl : 0 < f.natDegree) (hu : f.natDegree ≤ 4)
    (v : BoxCoeffs K d) : (pA f v).natDegree = d+64 := by
  unfold pA
  rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  have h1 := natDegree_mod_lt (X^(d+64)) hl.ne'
  have h2 := natDegree_sub_le (1:K[X]) (X^(d+64) % f)
  rw [natDegree_one] at h2
  have h3 := natDegree_mul_le (p:=f) (q:=rowPoly v 2)
  have h4 := rowDegree v 2
  exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)

lemma norm_degree {f : K[X]} (hl : 0 < f.natDegree) (hu : f.natDegree ≤ 4)
    (ell : K) (v : BoxCoeffs K d) :
    (pointNorm f ell v).natDegree = d + (3*d+256) := by
  rw [show d + (3*d+256) = 4*(d+64) by omega]
  refine normPoly_degree (by omega) hu (leadingDegree hl hu v) ?_ ?_ ?_
  · have h1 := natDegree_add_le (C ell) (f*rowPoly v 3)
    rw [natDegree_C] at h1
    have h2 := natDegree_mul_le (p:=f) (q:=rowPoly v 3)
    have h3 := rowDegree v 3
    unfold pB
    omega
  · have := rowDegree v 0
    omega
  · have := rowDegree v 1
    omega

lemma norm_avoids_zero {f : K[X]} (ell : K) (v : BoxCoeffs K d) {x : K}
    (hx : f.eval x = 0) : (pointNorm f ell v).eval x = 1 := by
  refine on_branch_point hx ?_
  simp only [pA,eval_add,eval_sub,eval_mul,eval_one,eval_mod_eq_self_of_root hx,hx]
  ring

end SunLow
