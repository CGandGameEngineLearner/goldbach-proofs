import Conjectures.CenterManuscripts.PlaneMazurBound.Field29
import Conjectures.CenterManuscripts.PlaneMazurBound.Models

noncomputable section
namespace X29
open Polynomial NumberField
open scoped nonZeroDivisors

def sexticZ : ℤ[X] := X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7

namespace Lift
open X13 (Form rat)
open X13.LocalSquare (cancel_const divides_when_reduction_zero primitive_mod residue_dvd
  cast_eval map_eval)

theorem denominator {u L V f : ℚ[X]} (hc : IsCoprime u L) (he : u ∣ L^2*f - V^2) :
    ∃ v, u ∣ f - v^2 := by
  obtain ⟨a,b,h⟩ := hc
  obtain ⟨w,hw⟩ := he
  refine ⟨b*V, b^2*w + a*(1+b*L)*f, ?_⟩
  linear_combination b^2*hw - (1+b*L)*f*h

variable (f : ℤ[X])

def Admissible (u : ℤ[X]) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : ℤ[X], u ∣ (n:ℤ[X])^2 * f - v^2

theorem admissible_exists {u : ℤ[X]} {v : ℚ[X]} (hu : Form u) (h : rat u ∣ rat f - v^2) :
    ∃ n, Admissible f u n := by
  obtain ⟨w,hw⟩ := h
  let V := IsLocalization.integerNormalization ℤ⁰ v
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  have hv : V.map (Int.castRingHom ℚ) = (a:ℚ[X])*v := by
    rw [← zsmul_eq_mul]
    exact he
  refine ⟨a.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero ha),V,?_⟩
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hu.1]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
    Polynomial.map_pow,hv]
  change rat u ∣ (a.natAbs:ℚ[X])^2 * rat f - ((a:ℚ[X])*v)^2
  have hn : (a.natAbs:ℚ[X])^2 = (a:ℚ[X])^2 := by
    rw [sq,sq,← Nat.cast_mul,← Int.cast_natCast,Int.natAbs_mul_self,Int.cast_mul]
  rw [hn]
  exact ⟨(a:ℚ[X])^2*w,by linear_combination (a:ℚ[X])^2 * hw⟩

theorem descend {u v : ℤ[X]} {p m : ℕ}
    (hu : u.IsPrimitive) (hp : p ≠ 0) (hm : 0 < m)
    (hv : u ∣ ((p*m:ℕ):ℤ[X])^2 * f - v^2)
    (hd : u.map (Int.castRingHom (ZMod p)) ∣ v.map (Int.castRingHom (ZMod p))) :
    Admissible f u m := by
  obtain ⟨q,hq⟩ := hd
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (fun _ => ZMod.intCast_surjective _) q
  have hz : (v-u*Q).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,hq,sub_self]
  obtain ⟨V,hV⟩ := divides_when_reduction_zero hz
  refine ⟨hm,V,cancel_const hu hp ?_⟩
  obtain ⟨w,hw⟩ := hv
  refine ⟨w+2*v*Q-u*Q^2,?_⟩
  rw [Nat.cast_mul] at hw
  linear_combination hw + (v-u*Q+p*V)*hV

theorem exclude_denominator {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible f u m → n ≤ m)
    (he : (n:ℤ[X])^2 * f - v^2 = u*w)
    (eu : aeval x u = 0) (ew : aeval x w = 0) : (n:L) ≠ 0 := by
  intro h0
  let p := ringChar L
  have hpn : p ∣ n := (ringChar.spec L n).mp h0
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero L p with h|h
    · exact h
    rw [h,zero_dvd_iff] at hpn
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have hpred : (n:(ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast,(CharP.cast_eq_zero_iff (ZMod p) p _).mpr hpn,map_zero]
  have he' : (v.map red)^2 + u.map red * w.map red = 0 := by
    have hm := congrArg (Polynomial.map red) he
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_pow,Polynomial.map_natCast,hpred] at hm
    linear_combination -hm
  have hmod : u.map red ∣ v.map red := by
    apply residue_dvd (eval₂RingHom (ZMod.castHom (dvd_refl p) L) x)
      (primitive_mod hu.1 hp) (natDegree_map_le.trans hu.2) he'
    · exact (cast_eval x u).trans eu
    · exact (cast_eval x w).trans ew
  obtain ⟨m,rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hless : m < p*m := by
    have e := Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    simpa only [one_mul] using e
  exact hless.not_ge (hmin m (descend f hu.1 hp.ne_zero hm ⟨w,he⟩ hmod))


theorem singular_point {L : Type*} [Field L] {x : L}
    (h2 : (2:L) ≠ 0) (hx : aeval x sexticZ = 0)
    (hd : aeval x (derivative sexticZ) = 0) :
    (29:L) = 0 ∧ (x = 11 ∨ x = 7 ∨ x = 13) := by
  norm_num [sexticZ,derivative_pow,map_ofNat] at hd hx
  have e : 2^3*(29:L)^3 = 0 := by
    linear_combination
      (75654*x^4-197244*x^3-746076*x^2-474544*x-162248)*hx +
      (-12609*x^5+41280*x^4+180886*x^3+107803*x^2-17822*x-117578)*hd
  have h29 : (29:L) = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ h2))
  refine ⟨h29,?_⟩
  have h : ((x-7)*(x-11)*(x-13))^2 = 0 := by
    linear_combination hx + (-2*x^5+55*x^4-734*x^3+5475*x^2-21470*x+34552)*h29
  have h' := eq_zero_of_pow_eq_zero h
  simp only [mul_eq_zero,sub_eq_zero] at h'
  exact h'.elim (fun t => t.elim (fun v => .inr (.inl v)) Or.inl) (fun v => .inr (.inr v))

theorem div29 {L : Type*} [Field L] (hp : (29:L) = 0) {P : ℤ[X]} (r : ℤ)
    (h : aeval (r:L) P = 0) : (29:ℤ) ∣ eval r P := by
  let _ : CharP L 29 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 29)).mpr
    (by simpa using hp)
  have he : ((eval r P:ℤ):L) = 0 := by
    have he := eval₂_at_apply (p:=P) (Int.castRingHom L) r
    exact he.symm.trans h
  simpa using (CharP.intCast_eq_zero_iff L 29 _).mp he

theorem lift29 {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (h29 : (29:L)=0) (hn : (n:L) ≠ 0)
    (he : (n:ℤ[X])^2*sexticZ-v^2=u*w) (hx : x = 7 ∨ x = 13)
    (hu : aeval x u = 0) (hv : aeval x v = 0) (hw : aeval x w = 0) : False := by
  obtain ⟨r,hr,rfl⟩ : ∃ r : ℤ, (r = 7 ∨ r = 13) ∧ x = (r:L) := by
    rcases hx with h|h
    · exact ⟨7,Or.inl rfl,by simpa using h⟩
    · exact ⟨13,Or.inr rfl,by simpa using h⟩
  obtain ⟨a,ha⟩ := div29 h29 r hu
  obtain ⟨b,hb⟩ := div29 h29 r hv
  obtain ⟨c,hc⟩ := div29 h29 r hw
  let m : ℤ := if r=7 then 784 else 103612
  have hm : eval r sexticZ = (29:ℤ) * m := by
    rcases hr with h|h <;> norm_num [sexticZ,m,h]
  have hm' : ¬ (29:ℤ) ∣ m := by unfold m; split <;> decide
  have h := congrArg (eval r) he
  rw [eval_sub,eval_mul,eval_pow,eval_natCast,eval_pow,eval_mul,ha,hb,hc,hm] at h
  have hd : (29:ℤ) ∣ (n:ℤ)^2*m := ⟨b^2+a*c,by linarith only [h]⟩
  have hp : Prime (29:ℤ) := by norm_num
  have hn' := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_right hm')
  obtain ⟨q,hq⟩ := hn'
  apply hn
  have hh := congrArg (fun z : ℤ => (z:L)) hq
  push_cast at hh
  rw [hh,h29,zero_mul]

theorem common {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible sexticZ u m → n ≤ m)
    (he : (n:ℤ[X])^2 * sexticZ - v^2 = u*w)
    (h0 : aeval x sexticZ = 0)
    (eu : aeval x u = 0) (ew : aeval x w = 0) :
    (2:L) = 0 ∨ (29:L) = 0 ∧ x = 11 := by
  have hdn := exclude_denominator _ hu hn hmin he eu ew
  have ev : aeval x v = 0 := by
    have hh := congrArg (aeval x) he
    simp only [map_sub,map_pow,map_mul,h0,eu,mul_zero,zero_sub,
      zero_mul,neg_eq_zero,sq_eq_zero_iff] at hh
    exact hh
  have hx' : aeval x (derivative sexticZ) = 0 := by
    have hd := congrArg derivative he
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_pow] at hd
    have hv := congrArg (aeval x) hd
    simp only [show (2:ℕ)-1=1 by decide,pow_one,map_sub,map_mul,
      map_add,map_natCast,map_pow,eu,ev,ew,h0,mul_zero,zero_mul,
      zero_add,sub_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hdn)

  by_cases h2 : (2:L) = 0
  · exact Or.inl h2
  obtain ⟨h29,h⟩ := singular_point h2 h0 hx'
  exact .inr ⟨h29,h.resolve_right (fun hr => lift29 h29 hdn he hr eu ev ew)⟩

end Lift
end X29
end

noncomputable section
namespace Level29
open Polynomial

def tr (w : ℚ[X]) : ℚ[X] :=
  C (w.coeff 0) * X^2 + C (w.coeff 1) * X + C (w.coeff 2)

def sext : ℚ[X] :=
  X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7

private theorem denom_coprime (a b c d n u v r : ℚ[X])
    (hd : u*d+v*n=1) (hc : r*c=1) :
    IsCoprime (a*d^2+b*d*n+c*n^2) d := by
  refine ⟨r*v^2, r*(c*(d*u^2+2*u*v*n)-v^2*(a*d+b*n)), ?_⟩
  calc
    _ = r*c*(u*d+v*n)^2 := by ring
    _ = 1 := by rw [hd, hc, one_pow, one_mul]

private theorem tri_coeff (w : ℚ[X]) (hw : w.natDegree = 2) :
    w = C (w.coeff 0) + C (w.coeff 1)*X + C (w.coeff 2)*X^2 := by
  calc
    w = ∑ i ∈ Finset.range (w.natDegree + 1), C (w.coeff i) * X^i :=
      w.as_sum_range_C_mul_X_pow
    _ = _ := by rw [hw]; simp [Finset.sum_range_succ]

private theorem change_coord (w V T L S d n u v : ℚ[X])
    (hw : w.natDegree = 2) (h : w ∣ F-V^2)
    (hT : T = C (w.coeff 0)*d^2 + C (w.coeff 1)*d*n + C (w.coeff 2)*n^2)
    (hd : u*d + v*n = 1)
    (hf : L^2*S = d^6-4*n*d^5-12*n^2*d^4+2*n^3*d^3+8*n^4*d^2+8*n^5*d-7*n^6) :
    ∃ M : ℚ[X], T ∣ L^2*S - M^2 := by
  have hw2 : w.coeff 2 ≠ 0 := by
    rw [← hw, coeff_natDegree, leadingCoeff_ne_zero]
    intro e
    rw [e, natDegree_zero] at hw
    exact Nat.zero_ne_add_one _ hw
  have hc : C ((w.coeff 2)⁻¹) * C (w.coeff 2) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw2, map_one]
  have hTc : IsCoprime T d := by
    rw [hT]
    exact denom_coprime _ _ _ _ _ _ _ _ hd hc
  obtain ⟨i,j,hij⟩ := hTc
  let I := Ideal.span ({T} : Set ℚ[X])
  let ρ := Ideal.Quotient.mk I
  have hρ : ρ T = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl T))
  have hj : ρ j * ρ d = 1 := by
    have h1 := congrArg ρ hij
    rw [map_add, map_mul, hρ, mul_zero, zero_add, map_mul, map_one] at h1
    exact h1
  let φ := ρ.comp (compRingHom (j*n))
  have hC (a : ℚ) : φ (C a) = ρ (C a) := by simp [φ]
  have hx : ρ d * φ X = ρ n := by
    have e : φ X = ρ (j*n) := by simp [φ]
    rw [e, map_mul, ← mul_assoc, mul_comm (ρ d), hj, one_mul]
  have hφ : φ w = 0 := by
    have hh : ρ (C (w.coeff 0))*ρ d^2 + ρ (C (w.coeff 1))*ρ d*ρ n +
        ρ (C (w.coeff 2))*ρ n^2 = 0 := by
      rw [hT, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow] at hρ
      exact hρ
    have hmul : (ρ d)^2 * φ w = 0 := by
      rw [tri_coeff w hw, map_add, map_add, map_mul, map_mul, map_pow, hC, hC, hC]
      rw [← hx] at hh
      convert hh using 1
      ring
    calc
      _ = (ρ j * ρ d)^2 * φ w := by rw [hj, one_pow, one_mul]
      _ = 0 := by rw [mul_pow, mul_assoc, hmul, mul_zero]
  have hV : φ F = (φ V)^2 := by
    obtain ⟨q,hq⟩ := h
    have hh := congrArg φ hq
    rw [map_sub, map_pow, map_mul, hφ, zero_mul, sub_eq_zero] at hh
    exact hh
  refine ⟨d^3 * V.comp (j*n), ?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ρ (L^2*S - (d^3 * V.comp (j*n))^2) = 0
  rw [map_sub, map_pow, map_mul ρ (d^3), map_pow, sub_eq_zero]
  change ρ (L^2*S) = (ρ d ^ 3 * φ V)^2
  calc
    _ = (ρ d)^6 * φ F := by
      rw [hf]
      simp only [F, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
      rw [← hx]
      ring
    _ = _ := by rw [hV]; ring

theorem shift (w V : ℚ[X]) (hw : w.natDegree = 2) (h : w ∣ F - V^2) :
    ∃ L M : ℚ[X], IsCoprime (tr w) L ∧ tr w ∣ L^2 * sext - M^2 := by
  obtain ⟨M,hM⟩ := change_coord w V (tr w) 1 sext X 1 0 1 hw h
    (by simp [tr]) (by ring) (by simp [sext])
  exact ⟨1, M, isCoprime_one_right, hM⟩

end Level29
end

noncomputable section
namespace Level29
open Polynomial
open X13 (rat)

def intU (a b c : ℤ) : ℤ[X] := C a+C b*X+C c*X^2

private theorem intDegree (a b c : ℤ) : (intU a b c).natDegree ≤ 2 := by
  unfold intU
  compute_degree!

private theorem intSe : rat X29.sexticZ = sext := by
  simp [rat,X29.sexticZ,sext]

private theorem intNorm (w : ℚ[X]) (hw : w.natDegree = 2) :
    ∃ a b c : ℤ, ∃ k : ℚ, k ≠ 0 ∧
      C k * w = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2 ∧
      (C c+C b*X+C a*X^2).IsPrimitive := by
  have hn : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨p, d, ⟨hp,hdeg⟩, hd, he⟩ := X13.Cover.integral_form hw.le hn
  have ep : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 := by
    have h : p.natDegree < 3 := by omega
    simpa [Finset.sum_range_succ] using p.as_sum_range_C_mul_X_pow' h
  refine ⟨p.coeff 2, p.coeff 1, p.coeff 0, d⁻¹, inv_ne_zero hd, ?_, ?_⟩
  · rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    simpa [rat] using congrArg rat ep
  · rw [← ep]
    exact hp

private theorem polyDiv (r a b c : ℤ) (ha : r ∣ a) (hb : r ∣ b) (hc : r ∣ c) :
    C r ∣ C a+C b*X+C c*X^2 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  exact ⟨C x+C y*X+C z*X^2, by simp only [map_mul]; ring⟩

private theorem intReverse (a b c : ℤ) (hp : (C c+C b*X+C a*X^2).IsPrimitive) :
    (C a+C b*X+C c*X^2).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro d hd
  rw [C_dvd_iff_dvd_coeff] at hd
  have ha := hd 0
  have hb := hd 1
  have hc := hd 2
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at ha hb hc
  norm_num at ha hb hc
  exact isPrimitive_iff_isUnit_of_C_dvd.mp hp d (polyDiv d c b a hc hb ha)

private theorem intTrace (w : ℚ[X]) (k : ℚ) (a b c : ℤ)
    (he : C k*w = C (c:ℚ) + C (b:ℚ)*X + C (a:ℚ)*X^2) :
    rat (intU a b c) = C k * tr w := by
  have hs : tr (C k*w) = C k * tr w := by
    simp [tr, coeff_C_mul] <;> ring
  rw [← hs, he]
  simp only [tr, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] <;>
    simp [rat, intU] <;> ring

private theorem scaleSquare (u L M D : ℚ[X]) (k : ℚ) (hk : k ≠ 0)
    (hc : IsCoprime u L) (he : u ∣ L^2 * D - M^2) :
    IsCoprime (C k*u) L ∧ C k*u ∣ L^2 * D - M^2 := by
  have hi : C k⁻¹ * C k = 1 := by rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  have hi' : IsCoprime (C k) L := ⟨C k⁻¹, 0, by rw [zero_mul, add_zero, hi]⟩
  refine ⟨hi'.mul_left hc, ?_⟩
  obtain ⟨q,hq⟩ := he
  refine ⟨C k⁻¹ * q, ?_⟩
  calc
    _ = u*q := hq
    _ = (C k⁻¹ * C k) * (u*q) := by rw [hi,one_mul]
    _ = _ := by ring

theorem integral (w V : ℚ[X]) (hw : w.natDegree = 2) (h : w ∣ F-V^2) :
    ∃ a b c : ℤ, ∃ k : ℚ, k ≠ 0 ∧
      C k * w = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2 ∧
      (C a+C b*X+C c*X^2).IsPrimitive ∧ ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c) ∧
      (intU a b c).natDegree ≤ 2 ∧
        ∃ L M : ℚ[X], IsCoprime (rat (intU a b c)) L ∧
          rat (intU a b c) ∣ L^2 * rat (X29.sexticZ) - M^2 := by
  obtain ⟨a,b,c,k,hk,he,hp⟩ := intNorm w hw
  have hp' := intReverse a b c hp
  refine ⟨a,b,c,k,hk,he,hp',?_,?_⟩
  · rintro ⟨ha,hb,hc⟩
    have hi := isPrimitive_iff_isUnit_of_C_dvd.mp hp' 2 (polyDiv 2 a b c ha hb hc)
    norm_num [Int.isUnit_iff] at hi
  obtain ⟨L,M,hc,hm⟩ := shift w V hw h
  refine ⟨intDegree _ _ _, L, M, ?_⟩
  rw [intTrace w k a b c he, intSe]
  exact scaleSquare _ _ _ _ k hk hc hm

open NumberField
end Level29
end

noncomputable section
namespace X29.Lift
open NumberField

theorem strip (p x y z : 𝓞 K) (hp : Prime p) (hx : x ≠ 0) (he : x*y = z^2)
    (Q : Ideal (𝓞 K) → Prop)
    (hm : ∀ (M : Ideal (𝓞 K)), M.IsMaximal → x ∈ M → y ∈ M → p ∈ M ∨ Q M) :
    ∃ (e : Bool) (a b t : 𝓞 K), a ≠ 0 ∧
      x = (if e then p else 1)*t^2*a ∧ a*b = z^2 ∧
      ∀ (M : Ideal (𝓞 K)), M.IsMaximal → a ∈ M → b ∈ M → Q M := by
  let k := multiplicity p x
  obtain ⟨a,ha,hnd⟩ := (FiniteMultiplicity.of_prime_left hp hx).exists_eq_pow_mul_and_not_dvd
  change x = p^k*a at ha
  refine ⟨decide (k % 2 = 1),a,p^k*y,p^(k/2),right_ne_zero_of_mul (ha ▸ hx),?_,?_,?_⟩
  · rw [ha]
    congr 1
    rw [← pow_mul]
    by_cases hk : k % 2 = 1
    · rw [ite_eq_left (by simp [hk]), ← pow_succ']
      congr 1
      omega
    · rw [ite_eq_right (by simp [hk]),one_mul]
      congr 1
      omega
  · rw [←mul_assoc,mul_comm a,←ha,he]
  · intro M hM ham hym
    have hn : p ∉ M := by
      intro hpm
      have ht := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
        (by simp [hp.ne_zero])
      have hEq := ht.eq_of_le hM.ne_top ((Ideal.span_singleton_le_iff_mem M).mpr hpm)
      rw [← hEq] at ham
      exact hnd (Ideal.mem_span_singleton.mp ham)
    exact (hm M hM (ha.symm ▸ M.mul_mem_left _ ham)
      ((hM.isPrime.mem_or_mem hym).resolve_left
        (fun h => hn (hM.isPrime.mem_of_pow_mem _ h)))).resolve_left hn

theorem factors [IsPrincipalIdealRing (𝓞 K)] (p q r x y z : 𝓞 K)
    (hp : Prime p) (hq : Prime q) (hr : Prime r) (hx : x ≠ 0) (he : x*y = z^2)
    (hm : ∀ (M : Ideal (𝓞 K)), M.IsMaximal → x ∈ M → y ∈ M → p ∈ M ∨ q ∈ M ∨ r ∈ M) :
    ∃ (ε : (𝓞 K)ˣ) (e f g : Bool) (w : 𝓞 K),
      x = (ε:𝓞 K)*(if e then p else 1)*(if f then q else 1)*(if g then r else 1)*w^2 := by
  obtain ⟨e,a,b,t,ha,hx',he',h'⟩ := strip p x y z hp hx he (fun M => q ∈ M ∨ r ∈ M) hm
  obtain ⟨f,c,d,v,hc,ha',he'',h''⟩ := strip q a b z hq ha he' (fun M => r ∈ M) h'
  obtain ⟨g,j,k,u,_,hc',he''',h'''⟩ := strip r c d z hr hc he'' (fun _ => False)
    (fun M hM h1 h2 => Or.inl (h'' M hM h1 h2))
  have cop : IsCoprime j k := by
    rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ h
    exact h''' M hM ((Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hsub))
      ((Ideal.span_singleton_le_iff_mem M).mp (le_sup_right.trans hsub))
  obtain ⟨w,ε,hw⟩ := exists_associated_pow_of_mul_eq_pow' cop he'''
  refine ⟨ε,e,f,g,t*v*u*w,?_⟩
  rw [hx',ha',hc',←hw]
  ring
end X29.Lift
end

noncomputable section
namespace X29
open Polynomial NumberField Module
open scoped nonZeroDivisors

def tauK : K := (-53*z^5+151*z^4+847*z^3+743*z^2-81*z-677)/116

theorem tau_props :
    tauK^6+tauK^5+4*tauK^4-9*tauK^3-6*tauK^2-29*tauK-29 = 0 ∧
    58*z = 5*tauK^5+4*tauK^4+21*tauK^3-28*tauK^2+29*tauK-58 ∧
    4*tauK^2 = -z^5+5*z^4+7*z^3-9*z^2+5*z-13 := by
  have h1 : 116*tauK = -53*z^5+151*z^4+847*z^3+743*z^2-81*z-677 := by
    unfold tauK
    ring
  have h2 : 116*tauK^2 = -29*z^5 + 145*z^4 + 203*z^3 - 261*z^2 + 145*z - 377 := by
    linear_combination tauK*h1 + ((-53*z^5 + 151*z^4 + 847*z^3 + 743*z^2 - 81*z - 677)/116)*h1 + ((2809*z^4 - 4770*z^3 - 52353*z^2 - 95234*z - 71723)/116)*z_sextic
  have h3 : 116*tauK^3 = 116*z^5 - 348*z^4 - 1682*z^3 - 1856*z^2 - 696*z + 2146 := by
    linear_combination tauK*h2 + ((-29*z^5 + 145*z^4 + 203*z^3 - 261*z^2 + 145*z - 377)/116)*h1 + ((1537*z^4 - 5916*z^3 - 18647*z^2 - 2900*z - 899)/116)*z_sextic
  have h4 : 116*tauK^4 = 261*z^5 - 1189*z^4 - 2523*z^3 + 2349*z^2 + 667*z + 261 := by
    linear_combination tauK*h3 + ((116*z^5 - 348*z^4 - 1682*z^3 - 1856*z^2 - 696*z + 2146)/116)*h1 + ((-6148*z^4 + 11368*z^3 + 106546*z^2 + 210714*z + 211874)/116)*z_sextic
  have h5 : 116*tauK^5 = -551*z^5 + 2349*z^4 + 5307*z^3 + 145*z^2 + 5017*z - 6061 := by
    linear_combination tauK*h4 + ((261*z^5 - 1189*z^4 - 2523*z^3 + 2349*z^2 + 667*z + 261)/116)*h1 + ((-13833*z^4 + 47096*z^3 + 197635*z^2 + 64728*z - 75197)/116)*z_sextic
  have h6 : 116*tauK^6 = -1160*z^5 + 4524*z^4 + 15428*z^3 - 6264*z^2 - 15428*z + 5800 := by
    linear_combination tauK*h5 + ((-551*z^5 + 2349*z^4 + 5307*z^3 + 145*z^2 + 5017*z - 6061)/116)*h1 + ((29203*z^4 - 90886*z^3 - 406377*z^2 - 400664*z - 490071)/116)*z_sextic
  refine ⟨?_,?_,?_⟩
  · linear_combination (1/116:K)*(h6+h5+4*h4-9*h3-6*h2-29*h1)
  · linear_combination (-1/116:K)*(5*h5+4*h4+21*h3-28*h2+29*h1)
  · linear_combination (1/29:K)*h2

def tau : 𝓞 K := by
  let T : ℤ[X] := X^6+X^5+4*X^4-9*X^3-6*X^2-29*X-29
  refine ⟨tauK,T,by unfold T; monicity!,?_⟩
  rw [← aeval_def]
  simpa only [T,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X] using tau_props.1

theorem tau_sq : 4*tau^2 = -α^5+5*α^4+7*α^3-9*α^2+5*α-13 := by
  apply Subtype.ext
  change 4*tauK^2 = -z^5+5*z^4+7*z^3-9*z^2+5*z-13
  exact tau_props.2.2

theorem norm_tau : Algebra.norm ℤ tau = -29 := by
  let T : ℚ[X] := X^6+X^5+4*X^4-9*X^3-6*X^2-29*X-29
  have ht : T.Monic := by unfold T; monicity!
  have hd : T.natDegree = 6 := by unfold T; compute_degree!
  have hk : aeval tauK T = 0 := by
    simpa only [T,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X] using tau_props.1
  let q : ℚ[X] := C ((58:ℚ)⁻¹)*(5*X^5+4*X^4+21*X^3-28*X^2+29*X-58)
  have hq : aeval tauK q = z := by
    simp only [q,map_mul,map_pow,map_add,map_sub,map_ofNat,map_inv₀,aeval_C,aeval_X]
    linear_combination (-1/58:K)*tau_props.2.1
  let _ : Module.Finite ℚ (AdjoinRoot T) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux ht.ne_zero)
  let m := AdjoinRoot.liftAlgHom T (Algebra.ofId ℚ K) tauK (by
    rw [Algebra.toRingHom_ofId,← aeval_def]; exact hk)
  have me (p) : m (AdjoinRoot.mk T p) = aeval tauK p := by
    unfold m
    rw [AdjoinRoot.liftAlgHom_mk,Algebra.toRingHom_ofId,← aeval_def]
  have hs : Function.Surjective m := by
    intro y
    obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g := F) y
    exact ⟨AdjoinRoot.mk T (p.comp q),by rw [me,aeval_comp,hq,eval_mk,hp]⟩
  have hi : Function.Injective m := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := m.toLinearMap) ?_).mpr hs
    rw [(AdjoinRoot.powerBasis ht.ne_zero).finrank,AdjoinRoot.powerBasis_dim,hd,X29.degree]
  let e := AlgEquiv.ofBijective m ⟨hi,hs⟩
  have hh : e (AdjoinRoot.mk T (X-C 0)) = (algebraMap (𝓞 K) K) tau := by
    change m (AdjoinRoot.mk T (X-C 0)) = tauK
    rw [me,map_sub,aeval_X,aeval_C,map_zero,sub_zero]
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ),←hh,Algebra.norm_eq_of_algEquiv]
  refine (AdjoinRoot.norm_mk_eq_resultant ht (X-C 0)).trans ?_
  rw [natDegree_X_sub_C,resultant_X_sub_C_right _ _ _ le_rfl,hd]
  norm_num [T]

theorem prime_tau : Prime tau := by
  refine Ideal.prime_of_irreducible_absNorm_span ?_
  rw [Nat.irreducible_iff_prime, Ideal.absNorm_span_singleton,norm_tau]
  decide

end X29
end

noncomputable section
namespace X29
open Polynomial NumberField
open X13 (Form rat)
open X13.LocalSquare (map_eval)

theorem norm_exclude (a b t : ℚ) (ha : a = 4 ∨ a = 1) (hb : b = 4 ∨ b = 1)
    (s : ℚ) (hs : s = 1 ∨ s = -1) (hn : s*a*b*(-29)*t^2 ≠ 0)
    (hm : IsSquare (s*a*b*(-29)*t^2)) : False := by
  have ht : t ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨z,hz⟩ := hm
  have hw : IsSquare (s*a*b*(-29)) := by
    refine ⟨z/t,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ht ht)]
    linear_combination hz
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hs with rfl|rfl <;> norm_num at hw <;> decide

theorem tau_not_needed {x : 𝓞 K} (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K)
    (he : x = (ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*tau*w^2)
    (hn : (Algebra.norm ℤ x : ℚ) ≠ 0) (hm : IsSquare (Algebra.norm ℤ x : ℚ)) : False := by
  rw [he] at hn hm
  simp only [map_mul,map_pow,norm_tau,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat] at hn hm
  refine norm_exclude _ _ _ ?_ ?_ _ ?_ hn hm
  · cases e <;> simp [norm_theta]
  · cases f <;> simp [norm_succ]
  · rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h|h <;> simp [h]

theorem alpha_root : aeval α sexticZ = 0 := by
  simpa only [sexticZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using sextic

theorem exceptional {L : Type*} [Field L] (q : 𝓞 K →+* L)
    (h : (2:L) = 0 ∨ (29:L) = 0 ∧ q α = 11) :
    q θ = 0 ∨ q (1+θ) = 0 ∨ q tau = 0 := by
  rcases h with h2 | ⟨h29,hα⟩
  · have h := congrArg q cubic
    rw [map_add,map_add,map_zero,map_pow,map_pow,map_ofNat,h2] at h
    have e : (q θ)^2*q (1+θ) = 0 := by
      rw [map_add,map_one]
      linear_combination h
    rcases mul_eq_zero.mp e with e|e
    · exact .inl (eq_zero_of_pow_eq_zero e)
    · exact .inr (.inl e)
  · right; right
    have h := congrArg q tau_sq
    simp only [map_mul,map_pow,map_neg,map_add,map_sub,map_ofNat,hα] at h
    have he : q tau ^ 2 = 0 := by
      linear_combination (-7)*h + ((q tau)^2+19208)*h29
    exact eq_zero_of_pow_eq_zero he

theorem descent [IsPrincipalIdealRing (𝓞 K)] (hp : Prime θ) (hq : Prime (1+θ))
    (u : ℤ[X]) (V L : ℚ[X]) (hu : u.IsPrimitive) (hd : u.natDegree ≤ 2)
    (hc : IsCoprime (rat u) L) (he : rat u ∣ L^2*rat sexticZ - V^2)
    (hn : (Algebra.norm ℤ (aeval α u) : ℚ) ≠ 0)
    (hm : IsSquare (Algebra.norm ℤ (aeval α u) : ℚ)) :
    ∃ (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K),
      aeval α u = (ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*w^2 := by
  classical
  obtain ⟨v,hv⟩ := Lift.denominator hc he
  have hform : Form u := ⟨hu,hd⟩
  have H := Lift.admissible_exists sexticZ hform hv
  obtain ⟨hdn,A,B,hAB⟩ := Nat.find_spec H
  have hx : aeval α u ≠ 0 := by
    intro heq
    simp [heq] at hn
  have hprod : aeval α u * -aeval α B = (aeval α A)^2 := by
    have h := congrArg (aeval α) hAB
    simp only [map_sub,map_pow,map_mul,alpha_root,mul_zero,zero_sub] at h
    rw [mul_neg,←h,neg_neg]
  have key (M : Ideal (𝓞 K)) (hM : M.IsMaximal)
      (huM : aeval α u ∈ M) (hbM : -aeval α B ∈ M) :
      θ ∈ M ∨ 1+θ ∈ M ∨ tau ∈ M := by
    let _ : Field (𝓞 K ⧸ M) := Ideal.Quotient.field M
    let q := Ideal.Quotient.mk M
    have e0 : aeval (q α) sexticZ = 0 := (map_eval α q _).trans (by rw [alpha_root,map_zero])
    have e1 : aeval (q α) u = 0 := (map_eval α q _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr huM)
    have e2 : aeval (q α) B = 0 := (map_eval α q _).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using M.neg_mem hbM))
    have h := exceptional q (Lift.common hform hdn (fun _ h => Nat.find_min' H h) hAB e0 e1 e2)
    simpa only [q,Ideal.Quotient.eq_zero_iff_mem] using h
  obtain ⟨ε,e,f,g,w,hx⟩ := Lift.factors θ (1+θ) tau _ _ _ hp hq prime_tau hx hprod key
  cases g
  · exact ⟨ε,e,f,w,by simpa using hx⟩
  · exact (tau_not_needed ε e f w hx hn hm).elim
end X29
end
