import Conjectures.CenterManuscripts.PlaneMazurBound.Modulo29
import Conjectures.CenterManuscripts.PlaneMazurBound.Ideals29

namespace X29.Test

variable {R : Type} [CommRing R]

def p (a b c : R) :=
  -a^3*c^2 + 3*a^2*b^2*c + 8*a^2*b*c^2 - 12*a^2*c^3 - a*b^4 - 4*a*b^3*c +
    12*a*b^2*c^2 + 2*a*b*c^3 - 8*a*c^4 - 7*c^5

def q (a b c : R) :=
  -3*a^2*b*c^2 - 4*a^2*c^3 + 4*a*b^3*c + 12*a*b^2*c^2 - 24*a*b*c^3 -
    2*a*c^4 - b^5 - 4*b^4*c + 12*b^3*c^2 + 2*b^2*c^3 - 8*b*c^4 + 8*c^5

open Polynomial

theorem clear_pair (x y : ℚ) :
    ∃ d m n : ℤ, (d:ℚ)*x=m ∧ (d:ℚ)*y=n ∧ ¬(2 ∣ d ∧ 2 ∣ m ∧ 2 ∣ n) := by
  classical
  let A (k : ℕ) := 0 < k ∧ ∃ m n : ℤ, (k:ℚ)*x=m ∧ (k:ℚ)*y=n
  have ex : ∃ k, A k := by
    refine ⟨x.den*y.den,Nat.mul_pos x.den_pos y.den_pos,
      x.num*(y.den:ℤ),y.num*(x.den:ℤ),?_,?_⟩
    · push_cast
      rw [← Rat.den_mul_eq_num x]
      ring
    · push_cast
      rw [← Rat.den_mul_eq_num y]
      ring
  obtain ⟨hp,m,n,hx,hy⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,m,n,by exact_mod_cast hx,by exact_mod_cast hy,?_⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  have e : Nat.find ex = 2*a.toNat := by omega
  have hh : A a.toNat := by
    refine ⟨by omega,b,c,?_,?_⟩
    · rw [e,hb] at hx
      push_cast at hx
      linarith
    · rw [e,hc] at hy
      push_cast at hy
      linarith
  have := Nat.find_min' ex hh
  omega

theorem coordinates (A B : ℚ) (v : ℚ[X])
    (hd : C A + C B*X+X^2 ∣ X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7-v^2) :
    ∃ x y : ℚ, x^2-A*y^2 = p A B 1 ∧ 2*x*y-B*y^2 = q A B 1 := by
  let t : QuadraticAlgebra ℚ (-A) (-B) := ⟨0,1⟩
  have h : aeval t (C A+C B*X+X^2) = 0 := by
    rw [map_add,map_add,map_mul,map_pow,aeval_C,aeval_C,aeval_X]
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap,t,sq]
  obtain ⟨w,hw⟩ := hd
  have e := congrArg (aeval t) hw
  rw [map_mul,h,zero_mul,map_sub,sub_eq_zero] at e
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] at e
  refine ⟨(aeval t v).re,(aeval t v).im,?_,?_⟩
  · have he := congrArg QuadraticAlgebra.re e
    norm_num [t,pow_succ,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] at he
    unfold p
    linear_combination -he
  · have he := congrArg QuadraticAlgebra.im e
    norm_num [t,pow_succ,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] at he
    unfold q
    linear_combination -he

theorem clear_coordinates (a b c : ℤ) (v : ℚ[X]) (hc : c ≠ 0)
    (hd : C (a:ℚ)+C (b:ℚ)*X+C (c:ℚ)*X^2 ∣ X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7-v^2) :
    ∃ d m n : ℤ, ¬(2 ∣ d ∧ 2 ∣ m ∧ 2 ∣ n) ∧
      d^2*p a b c = (c*m^2-a*n^2)*c^4 ∧
      d^2*q a b c = (2*c*m*n-b*n^2)*c^4 := by
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have ht : C ((a:ℚ)/c) + C ((b:ℚ)/c)*X+X^2 ∣ C (a:ℚ)+C (b:ℚ)*X+C (c:ℚ)*X^2 := by
    refine ⟨C (c:ℚ),?_⟩
    rw [add_mul,add_mul,mul_right_comm (C ((b:ℚ)/c)) X,← map_mul,←map_mul,
        div_mul_cancel₀ _ hc',div_mul_cancel₀ _ hc',mul_comm (X^2)]
  obtain ⟨x,y,hx,hy⟩ := coordinates ((a:ℚ)/c) ((b:ℚ)/c) v (dvd_trans ht hd)
  · obtain ⟨d,m,n,hm,hn,hp⟩ := clear_pair x y
    refine ⟨d,m,n,hp,?_,?_⟩
    · apply Int.cast_injective (α:=ℚ)
      unfold p at hx ⊢
      push_cast
      rw [← hm,←hn]
      field_simp at hx
      linear_combination -(d:ℚ)^2*hx
    · apply Int.cast_injective (α:=ℚ)
      unfold q at hy ⊢
      push_cast
      rw [← hm,←hn]
      field_simp at hy
      linear_combination -(d:ℚ)^2*hy
end X29.Test

namespace X29.Test
abbrev K16 := ZMod 16

abbrev Residue (a b : K16) : Prop :=
  2*(a-7) = 0 ∧ 2*(b-5) = 0 ∨
  2*(a-7) = 0 ∧ 2*(b-1) = 0 ∨
  2*(a-1) = 0 ∧ 2*(b-1) = 0 ∨
  2*(a-5) = 0 ∧ 2*(b-7) = 0 ∨
  2*(a-1) = 0 ∧ 2*(b-7) = 0 ∨
  2*(a-5) = 0 ∧ 2*(b-5) = 0 ∨
  2*(a-7) = 0 ∧ 2*(b-0) = 0 ∨
  2*(a-3) = 0 ∧ 2*(b-2) = 0 ∨
  2*(a-3) = 0 ∧ 2*(b-6) = 0

abbrev Good (a : K16) : Prop :=
  ∀ b : K16, Residue a b → ∀ m n : K16,
    let X := m^2-a*n^2
    let Y := 2*m*n-b*n^2
    let P := p a b 1
    let Q := q a b 1
    (X = 0 → Y = 0 → 8*m=0 ∧ 8*n=0) ∧
    (X = P → Y = Q → False) ∧
    (X = 4*P → Y = 4*Q → 8*m=0 ∧ 8*n=0) ∧
    (X = 9*P → Y = 9*Q → False)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good1 : Good 1 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good3 : Good 3 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good5 : Good 5 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good7 : Good 7 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good9 : Good 9 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good11 : Good 11 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good13 : Good 13 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem good15 : Good 15 := by decide +kernel

theorem tab (a b : K16) (hr : Residue a b) (m n t : K16)
    (h1 : t^2*p a b 1 = m^2-a*n^2) (h2 : t^2*q a b 1 = 2*m*n-b*n^2) :
    8*t=0 ∧ 8*m=0 ∧ 8*n=0 := by
  have cases : ∀ u v : K16, Residue u v → u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15 := by decide +kernel
  have row : Good a := by
    rcases cases a b hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact good1
    · exact good3
    · exact good5
    · exact good7
    · exact good9
    · exact good11
    · exact good13
    · exact good15
  have key : ∀ d : K16, d^2=0 ∧ 8*d=0 ∨ d^2=1 ∨ d^2=4 ∧ 8*d=0 ∨ d^2=9 := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := row b hr m n
  rcases key t with ⟨ht,h⟩|ht|⟨ht,h⟩|ht <;> rw [ht] at h1 h2
  · rw [zero_mul] at h1 h2
    exact ⟨h,ha h1.symm h2.symm⟩
  · rw [one_mul] at h1 h2
    exact (hb h1.symm h2.symm).elim
  · exact ⟨h,hc h1.symm h2.symm⟩
  · exact (hd h1.symm h2.symm).elim

theorem even (t : ℤ) : 8*(t : K16) = 0 ↔ 2 ∣ t := by
  have h : (8 : K16)*(t : K16) = ((8*t : ℤ) : K16) := by push_cast; rfl
  rw [h,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem invert {c : ℤ} (hc : ¬2 ∣ c) : ∃ u : K16, u*c = 1 := by
  have h : ∀ v : K16, 8*v ≠ 0 → ∃ u : K16, u*v = 1 := by decide +kernel
  exact h c (mt (even c).mp hc)

theorem pair {x y : ℤ} (u : K16) (hu : u*y=1) (i : ℕ)
    (hi : (x - i*y) % 8 = 0) : 2*(u*x-(i:K16))=0 := by
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hi
  have he := congrArg (fun z : ℤ => (z:K16)) hk
  push_cast at he
  have ht : (2:K16)*8=0 := by decide
  linear_combination 2*u*he + 2*i*hu + u*k*ht

theorem residue {a b c : ℤ} (h : bad a b c) (u : K16) (hu : u*c = 1) :
    Residue (u*a) (u*b) := by
  rcases h with ⟨_,h⟩
  have hs (x : ℤ) (i : ℕ) := pair (x:=x) u hu i
  unfold Residue
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · have h1 := hs a 7 (by simpa using ha)
    have h2 := hs b 5 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inl ⟨h1,h2⟩
  · have h1 := hs a 7 (by simpa using ha)
    have h2 := hs b 1 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inl ⟨h1,h2⟩)
  · have h1 := hs a 1 (by simpa using ha)
    have h2 := hs b 1 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))
  · have h1 := hs a 5 (by simpa using ha)
    have h2 := hs b 7 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))
  · have h1 := hs a 1 (by simpa using ha)
    have h2 := hs b 7 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))
  · have h1 := hs a 5 (by simpa using ha)
    have h2 := hs b 5 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))))
  · have h1 := hs a 7 (by simpa using ha)
    have h2 := hs b 0 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,by simpa using h2⟩))))))
  · have h1 := hs a 3 (by simpa using ha)
    have h2 := hs b 2 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))))))
  · have h1 := hs a 3 (by simpa using ha)
    have h2 := hs b 6 (by simpa using hb)
    norm_num at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h1,h2⟩))))))))

end X29.Test
namespace X29.Test
open Polynomial
open X13 (rat)

theorem homogenize {R : Type} [CommRing R] (a b c u m n d : R) (hu : u*c=1)
    (h1 : d^2*p a b c = (c*m^2-a*n^2)*c^4)
    (h2 : d^2*q a b c = (2*c*m*n-b*n^2)*c^4) :
    d^2*p (u*a) (u*b) 1 = m^2-u*a*n^2 ∧
    d^2*q (u*a) (u*b) 1 = 2*m*n-u*b*n^2 := by
  have hp : p (u*a) (u*b) 1 = u^5*p a b c := by
    rw [← hu]
    unfold p
    ring
  have hq : q (u*a) (u*b) 1 = u^5*q a b c := by
    rw [← hu]
    unfold q
    ring
  rw [hp,hq,mul_left_comm (d^2),h1,mul_left_comm (d^2),h2]
  constructor
  · rw [show u^5*((c*m^2-a*n^2)*c^4) =
        (u*c)^4*((u*c)*m^2-u*a*n^2) by ring,hu,one_pow,one_mul,one_mul]
  · rw [show u^5*((2*c*m*n-b*n^2)*c^4) =
        (u*c)^4*(2*(u*c)*m*n-u*b*n^2) by ring,hu,one_pow,mul_one,one_mul]

theorem not_bad (a b c : ℤ) (v : ℚ[X])
    (h : rat (C a+C b*X+C c*X^2) ∣ rat sexticZ - v^2) : ¬bad a b c := by
  intro hb
  have h0 : c ≠ 0 := fun e => hb.1 (e.symm ▸ dvd_zero _)
  obtain ⟨d,m,n,hn,h1,h2⟩ := clear_coordinates a b c v h0
    (by simpa [rat,sexticZ] using h)
  obtain ⟨u,hu⟩ := invert hb.1
  have h1' := congrArg (Int.castRingHom K16) h1
  have h2' := congrArg (Int.castRingHom K16) h2
  simp only [p,q,map_pow,map_add,map_sub,map_neg,map_mul,map_ofNat,
    Int.coe_castRingHom] at h1' h2'
  obtain ⟨hx,hy⟩ := homogenize (a:K16) b c u m n d hu h1' h2'
  obtain ⟨hd,hm,hn'⟩ := tab _ _ (residue hb u hu) m n d hx hy
  exact hn ⟨(even d).mp hd,(even m).mp hm,(even n).mp hn'⟩
end X29.Test
