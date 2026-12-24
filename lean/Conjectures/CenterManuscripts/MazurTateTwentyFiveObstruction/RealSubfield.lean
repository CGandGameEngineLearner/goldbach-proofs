import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloBase

namespace M25.Cyclo
open NumberField IsCyclotomicExtension Polynomial
noncomputable section

def bar : O →+* O :=
  RingOfIntegers.mapRingHom (fromZetaAut
    ((zeta_spec 5 ℚ L).pow_of_coprime 4 (by decide))
    (cyclotomic.irreducible_rat (by decide))).toRingEquiv.toRingHom

theorem bar_gen : bar ξ = ξ^4 := by
  apply RingOfIntegers.ext
  rw [bar, RingOfIntegers.mapRingHom_apply]
  change _ = (algebraMap O L) (ξ^4)
  rw [map_pow]
  exact fromZetaAut_spec ((zeta_spec 5 ℚ L).pow_of_coprime 4 (by decide))
    (cyclotomic.irreducible_rat (by decide))

def τ : O := 1+2*(ξ+ξ^4)
theorem tau_sq : τ^2 = 5 := by
  unfold τ
  linear_combination (4*ξ^4-4*ξ^3+8*ξ-4)*geom

theorem tau_pos : 2*(1+ξ)*(1+ξ^4) = 3+τ := by
  unfold τ
  linear_combination (2*ξ-2)*geom

theorem tau_neg : 2*(1-ξ)*(1-ξ^4) = 5-τ := by
  unfold τ
  linear_combination (2*ξ-2)*geom

theorem tau_form (x y : O) : 2*(x+ξ*y)*(x+ξ^4*y) = 2*x^2-x*y+2*y^2+τ*(x*y) := by
  unfold τ
  linear_combination 2*y^2*fifth

theorem tau_indep {a b c d : ℤ} (h : (a:O)+τ*b = c+τ*d) : a=c ∧ b=d := by
  have h0 : lin (a-c-(b-d)) 0 (-2*(b-d)) (-2*(b-d)) = 0 := by
    unfold lin
    push_cast
    unfold τ at h
    linear_combination h - 2*((b:O)-d)*geom
  obtain ⟨ha,_,hb,_⟩ := lin_zero h0
  omega

theorem tau_norm (w : O) : ∃ A B : ℤ, 2*w*bar w = A+τ*B := by
  obtain ⟨a,b,c,d,rfl⟩ := gen w
  refine ⟨2*a^2-a*b-a*c-a*d+2*b^2-b*c-b*d+2*c^2-c*d+2*d^2,
    a*b-a*c-a*d+b*c-b*d+c*d,?_⟩
  have h2 : (ξ^4)^2 = ξ^3 := by rw [←pow_mul,show 4*2=5+3 by decide,pow_add,fifth,one_mul]
  have h3 : (ξ^4)^3 = ξ^2 := by rw [←pow_mul,show 4*3=5*2+2 by decide,pow_add,
    pow_mul,fifth,one_pow,one_mul]
  unfold lin τ
  simp only [map_add,map_mul,map_pow,map_intCast,bar_gen,h2,h3]
  push_cast
  linear_combination (2*(a:O)*c+2*a*d-2*b^2+2*b*d*ξ^3+2*b*d-2*c^2-2*d^2+
    ξ^2*(2*b*c-2*b*d+2*c*d)+ξ*(2*b^2-2*b*c+2*c^2-2*c*d+2*d^2))*geom

def real0 (A B : ℤ) : ℤ := A^5+50*A^3*B^2+125*A*B^4
def real1 (A B : ℤ) : ℤ := 5*B*(A^4+10*A^2*B^2+5*B^4)

theorem tau_pow (A B : ℤ) : ((A:O)+τ*B)^5 = real0 A B+τ*real1 A B := by
  unfold real0 real1
  push_cast
  linear_combination (10*(A:O)^3*B^2+10*A^2*B^3*τ+(5*A*B^4+B^5*τ)*(τ^2+5))*tau_sq

theorem tau_mul (p q r s : ℤ) :
    ((p:O)+τ*q)*(r+τ*s) = ↑(p*r+5*q*s)+τ*↑(q*r+p*s) := by
  push_cast
  linear_combination (q:O)*s*tau_sq

end
end M25.Cyclo
