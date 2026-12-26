import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCycles

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {K : Type*} [Field K]

section Generic
variable {R : Type*} [CommRing R]
def col (a b f J L d x y z : R) : I → R :=
  ![J*(f*b)+f^2*x,L*(f*a)+f^2*y,d+f^2*z]

set_option maxHeartbeats 2000000 in
lemma lead_nil (a b c f J L d x y z : R) (i j : I) (hij : i ≠ j)
    (hf : f^(level i j + 1) = 0) (p : I) :
    (∑ r : I, cycle (f*a) (f*b) (f*c) i j p r * col a b f J L d x y z r) =
      f^(level i j)*leading a b c J L d i j p := by
  have h3 : f^3 = 0 := by
    exact pow_eq_zero_of_le (by unfold level;split_ifs <;> omega : level i j + 1 ≤ 3) hf
  have h4 : f^4 = 0 := pow_eq_zero_of_le (by decide : 3 ≤ 4) h3
  have h5 : f^5 = 0 := pow_eq_zero_of_le (by decide : 3 ≤ 5) h3
  have h6 : f^6 = 0 := pow_eq_zero_of_le (by decide : 3 ≤ 6) h3
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [level] at hf
    fin_cases p <;> simp [cycle,refl,col,leading,level,Fin.sum_univ_three,pow_two] <;>
      ring_nf <;> simp only [hf,h3,h4,h5,h6,zero_mul,add_zero,sub_zero,neg_zero]
end Generic

section Generic
variable {R : Type*} [CommRing R]
lemma map_cycle {S : Type*} [CommRing S] (g : R →+* S) (a b c : R) (i j : I) :
    g.mapMatrix (cycle a b c i j) = cycle (g a) (g b) (g c) i j := by
  rw [cycle,map_sub,map_pow,map_mul,map_refl,map_refl,map_one];rfl
lemma map_lead {S : Type*} [CommRing S] (g : R →+* S) (a b c J L d : R) (i j p : I) :
    g (leading a b c J L d i j p) = leading (g a) (g b) (g c) (g J) (g L) (g d) i j p := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;> simp [leading,map_ofNat]

lemma lead_entry {f a b c J L d : R} {B : Mat R} (i j : I) (hij : i ≠ j)
    (h0 : f^2 ∣ B 0 2 - J*(f*b)) (h1 : f^2 ∣ B 1 2 - L*(f*a)) (h2 : f^2 ∣ B 2 2 - d)
    (p : I) : f^(level i j+1) ∣ (cycle (f*a) (f*b) (f*c) i j * B) p 2 -
      f^level i j * leading a b c J L d i j p := by
  obtain ⟨x,hx⟩ := h0
  obtain ⟨y,hy⟩ := h1
  obtain ⟨z,hz⟩ := h2
  let g := Ideal.Quotient.mk (Ideal.span ({f^(level i j+1)} : Set R))
  have hf : g f ^ (level i j+1) = 0 := by
    rw [← map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hc (r : I) : g (B r 2) = col (g a) (g b) (g f) (g J) (g L) (g d) (g x) (g y) (g z) r := by
    rcases (by decide : ∀ i : I, i=0 ∨ i=1 ∨ i=2) r with rfl|rfl|rfl
    · rw [sub_eq_iff_eq_add'.mp hx];simp [col]
    · rw [sub_eq_iff_eq_add'.mp hy];simp [col]
    rw [sub_eq_iff_eq_add'.mp hz];simp [col]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change (g.mapMatrix (cycle (f*a) (f*b) (f*c) i j * B)) p 2 = g _
  rw [map_mul,map_cycle,map_mul,map_mul,map_mul,map_mul,map_pow,map_lead,Matrix.mul_apply]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,hc]
  exact lead_nil _ _ _ _ _ _ _ _ _ _ i j hij hf p
end Generic

end
end SFD.Alt
