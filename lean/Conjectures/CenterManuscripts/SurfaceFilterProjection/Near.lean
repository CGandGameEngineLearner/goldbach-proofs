import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Frame

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)

lemma zdvd {x y : A.I → ℤ} : A.z x ∣ A.z y ↔ ∀ᶠ i in A.U.toFilter, x i ∣ y i := by
  constructor
  · rintro ⟨m,hm⟩
    induction m using Germ.inductionOn with | _ m =>
    change A.z y = A.z (fun i => x i * m i) at hm
    exact (A.zeq.mp hm).mono fun i hi => ⟨m i,hi⟩
  · intro h
    exact ⟨A.z (fun i => y i / x i), (A.zeq (y:=fun i => x i * (y i / x i))).mpr
      (h.mono fun i hi => (Int.mul_ediv_cancel' hi).symm)⟩

lemma zpow {x y : A.Z} {n : ℕ} (hn : n ≠ 0) (h : x^n ∣ y^n) : x ∣ y := by
  induction x,y using Germ.inductionOn₂ with | _ x y =>
  change A.z (x^n) ∣ A.z (y^n) at h
  exact A.zdvd.mpr ((A.zdvd.mp h).mono fun i hi => (Int.pow_dvd_pow_iff hn).mp hi)

lemma bpow {d : A.Z} (h : A.B d) (n : ℕ) : A.B (d^n) := by
  induction n with
  | zero => rw [pow_zero]; exact A.b1
  | succ n ih => rw [pow_succ];exact A.bmul ih h

def J : Ideal A.R :=
  { carrier := {x | ∀ d : A.Z, A.B d → d ≠ 0 → ∃ a : A.Z, x = A.iZ (d*a)}, add_mem' := by
      intro x y hx hy d hd he
      obtain ⟨a,ha⟩ := hx d hd he
      obtain ⟨b,hb⟩ := hy d hd he
      exact ⟨a+b,by rw [ha,hb,mul_add,map_add]⟩
    zero_mem' := fun _ _ _ => ⟨0,by simp⟩
    smul_mem' := by
      intro x y hy d hd he
      obtain ⟨n,m,hm,hm0,hx⟩ := A.rep x
      obtain ⟨a,ha⟩ := hy (m*d) (A.bmul hm hd) (mul_ne_zero hm0 he)
      refine ⟨n*a,?_⟩
      rw [smul_eq_mul,ha,mul_assoc,map_mul,← mul_assoc,hx,← map_mul]
      congr 1;ring }

lemma intJ {x : A.R} (h : x ∈ A.J) : ∃ a : A.Z, x = A.iZ a := h 1 A.b1 one_ne_zero |>.imp
  (fun _ he => by rwa [one_mul] at he)
lemma dvdJ {x d : A.Z} (h : A.iZ x ∈ A.J) (hd : A.B d) (he : d ≠ 0) : d ∣ x := by
  obtain ⟨a,ha⟩ := h d hd he
  exact ⟨a,A.iZ_inj ha⟩
lemma radJ {x : A.R} {k : ℕ} (hk : k ≠ 0) (hx : x^k ∈ A.J) : x ∈ A.J := by
  obtain ⟨n,d,hd,hd0,h⟩ := A.rep x
  intro e he he0
  have he' := A.bmul hd he
  have h1 : A.iZ (n^k) ∈ A.J := by
    rw [map_pow,← h,mul_pow]
    exact Ideal.mul_mem_right _ _ hx
  obtain ⟨a,ha⟩ := A.zpow hk (A.dvdJ h1 (A.bpow he' k) (pow_ne_zero _ (mul_ne_zero hd0 he0)))
  refine ⟨a,mul_right_cancel₀ ((map_ne_zero_iff A.iZ A.iZ_inj).mpr hd0) ?_⟩
  rw [h,ha,← map_mul];congr 1;ring

abbrev res := Ideal.Quotient.mk A.J
lemma eqJ {x y : A.R} : A.res x = A.res y ↔ x - y ∈ A.J := Ideal.Quotient.eq
lemma pick {x : A.R} {y : A.Z} (h : A.res x = A.res (A.iZ y)) :
    ∃ z : A.Z, A.iZ z = x := by
  obtain ⟨a,ha⟩ := A.intJ (A.eqJ.mp h)
  exact ⟨a+y,by rw [map_add,← ha,sub_add_cancel]⟩

lemma cancelHigh {a b x y : A.R} {m n : ℕ} (ha : A.res a = A.res b)
    (he : A.res (a^m*x) = A.res (b^m*y)) (hn : n < m) :
    A.res (a^(m-n)*x) = A.res (b^(m-n)*y) := by
  simp only [map_mul,map_pow,← ha] at he ⊢
  have h : a^m * (x-y) ∈ A.J := by rw [mul_sub]; exact A.eqJ.mp (by simpa [map_mul,map_pow] using he)
  rw [← sub_eq_zero,← mul_sub,← map_sub,← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  apply A.radJ (by omega : m+1 ≠ 0)
  rw [mul_pow,← pow_mul,pow_succ (x-y)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show m ≤ (m-n)*(m+1) from by
    have := Nat.le_mul_of_pos_left (m+1) (by omega : 0 < m-n);omega)
  rw [ht,pow_add]
  convert Ideal.mul_mem_left A.J (a^t*(x-y)^m) h using 1;ring

end Frame

end
end SFP
