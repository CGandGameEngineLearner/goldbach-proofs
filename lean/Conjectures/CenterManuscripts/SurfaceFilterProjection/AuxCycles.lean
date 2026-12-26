import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxWindowShape

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {K : Type*} [Field K]

section Generic
variable {R : Type*} [CommRing R]
def refl (a b c : R) : I → Mat R
  | 0 => !![-1,c,b;0,1,0;0,0,1]
  | 1 => !![1,0,0;c,-1,a;0,0,1]
  | 2 => !![1,0,0;0,1,0;b,a,-1]
def cycle (a b c : R) (i j : I) := (refl a b c i * refl a b c j)^2 - 1

set_option maxHeartbeats 2000000 in
lemma cycle_zero (i j : I) : cycle (0:R) 0 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> apply Matrix.ext <;> intro p q <;> fin_cases p <;> fin_cases q <;>
    simp [cycle,refl,pow_two,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> ring

lemma map_refl {S : Type*} [CommRing S] (g : R →+* S) (a b c : R) (i : I) :
    g.mapMatrix (refl a b c i) = refl (g a) (g b) (g c) i := by
  fin_cases i <;> apply Matrix.ext <;> intro p q <;> fin_cases p <;> fin_cases q <;>
    simp [refl,RingHom.mapMatrix_apply]

lemma cycle_div {a b c F : R} (ha : F ∣ a) (hb : F ∣ b) (hc : F ∣ c)
    (i j : I) : ∀ p q, F ∣ cycle a b c i j p q := by
  let g := Ideal.Quotient.mk (Ideal.span ({F} : Set R))
  have h {x : R} : F ∣ x ↔ g x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have he : g.mapMatrix (cycle a b c i j) = 0 := by
    rw [cycle,map_sub,map_pow,map_mul,map_refl,map_refl,map_one,h.mp ha,h.mp hb,h.mp hc]
    exact cycle_zero i j
  intro p q
  exact h.mpr (congrFun (congrFun he p) q)

def level (i j : I) := if i ≠ 2 ∧ j ≠ 2 then 2 else 1
def leading (a b c J L d : R) : I → I → I → R
  | 0,1 => ![c*a*(2*L-d),c*b*(d-2*J),0]
  | 1,0 => ![-(c*a*(2*L-d)),-(c*b*(d-2*J)),0]
  | 0,2 => ![2*b*d,0,0]
  | 2,0 => ![-(2*b*d),0,0]
  | 1,2 => ![0,2*a*d,0]
  | 2,1 => ![0,-(2*a*d),0]
  | _,_ => ![0,0,0]
end Generic

end
end SFD.Alt
