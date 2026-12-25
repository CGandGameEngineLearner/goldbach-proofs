import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Quartic

noncomputable section
open Polynomial
namespace SunLow
variable {K : Type} [Field K]

def evenPart (f A B C D : K[X]) : K[X] :=
  A^2 + f*(C^2 - 2*B*D)
def oddPart (f A B C D : K[X]) : K[X] :=
  2*A*C - B^2 - f*D^2
def normPoly (f A B C D : K[X]) :=
  evenPart f A B C D ^ 2 - f * oddPart f A B C D ^ 2

lemma quartic_norm_factor {R : Type} [CommRing R] (a b c d y i : R)
    (hi : i^2 = -1) :
    let v := fun x : R => a + b*x + c*x^2 + d*x^3
    v y * v (-y) * (v (i*y) * v (-(i*y))) =
      (a^2+y^4*(c^2-2*b*d))^2 - y^4*(2*a*c-b^2-y^4*d^2)^2 := by
  let v := fun x : R => a + b*x + c*x^2 + d*x^3
  have he (x : R) : v x * v (-x) =
      a^2+x^4*(c^2-2*b*d) + x^2*(2*a*c-b^2-x^4*d^2) := by unfold v;ring
  change v y * v (-y) * (v (i*y) * v (-(i*y))) = _
  have hi4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,hi];ring
  rw [he,he,mul_pow,hi4,mul_pow,hi]
  ring

lemma on_branch_point {f A B C D : K[X]} {x : K}
    (hx : f.eval x = 0) (ha : A.eval x = 1) : (normPoly f A B C D).eval x = 1 := by
  simp [normPoly,evenPart,hx,ha]

lemma normPoly_degree {M : ℕ} {f A B C D : K[X]} (hm : 5 ≤ M)
    (hf : f.natDegree ≤ 4) (ha : A.natDegree = M)
    (hb : B.natDegree + 2 ≤ M) (hc : C.natDegree + 3 ≤ M) (hd : D.natDegree + 4 ≤ M) :
    (normPoly f A B C D).natDegree = 4*M := by
  have h2 : (2:K[X]).natDegree = 0 := by simp
  have hbd : (2*B*D).natDegree ≤ B.natDegree + D.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      (natDegree_mul_le.trans (by rw [h2,zero_add])) _)
  have hac : (2*A*C).natDegree ≤ A.natDegree + C.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      (natDegree_mul_le.trans (by rw [h2,zero_add])) _)
  have he : (evenPart f A B C D).natDegree = 2*M := by
    rw [evenPart,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow,ha]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have hu := natDegree_sub_le (C^2) (2*B*D)
    rw [natDegree_pow] at hu ⊢
    omega
  have ho : (oddPart f A B C D).natDegree + 3 ≤ 2*M := by
    have h1 := natDegree_sub_le (2*A*C) (B^2)
    have h3 := natDegree_mul_le (p:=f) (q:=D^2)
    rw [natDegree_pow] at h1 h3
    unfold oddPart
    have h4 := natDegree_sub_le (2*A*C-B^2) (f*D^2)
    omega
  rw [normPoly,natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow,he]
  · omega
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_pow]
    omega

end SunLow
