import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Core

/- To remove all local obstructions at once, minimize the common
denominator d in d²F = V² + uW over arbitrary integral V and W.
Any common zero of u and W in a residue field leads to either a
smaller denominator or a singular point of F. The latter cases
are excluded by the cubic modulo 2 and the value at 3 modulo 169. -/

namespace X13.LocalSquare

open Polynomial
open scoped nonZeroDivisors

noncomputable def sextic : ℤ[X] := X^6 + 2*X^5 + X^4 + 2*X^3 + 6*X^2 + 4*X + 1

theorem sextic_rat : rat sextic = F := by
  simp [rat,sextic,F]

/-- No bound on the degrees of the auxiliary polynomials is required.
This permits changing their representatives in a residue field. -/
def Admissible (u : ℤ[X]) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : ℤ[X], u ∣ (n:ℤ[X])^2 * sextic - v^2

theorem admissible_exists {u : ℤ[X]} {v : ℚ[X]} (h : Pair u v) :
    ∃ n, Admissible u n := by
  obtain ⟨hu,_,w,_,hw⟩ := h
  let V := IsLocalization.integerNormalization ℤ⁰ v
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  have hv : V.map (Int.castRingHom ℚ) = (a:ℚ[X])*v := by
    rw [← zsmul_eq_mul]
    exact he
  refine ⟨a.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero ha),V,?_⟩
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hu.1]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
    Polynomial.map_pow,hv]
  change rat u ∣ (a.natAbs:ℚ[X])^2 * rat sextic - ((a:ℚ[X])*v)^2
  have hn : (a.natAbs:ℚ[X])^2 = (a:ℚ[X])^2 := by
    rw [sq,sq,← Nat.cast_mul,← Int.cast_natCast,Int.natAbs_mul_self,Int.cast_mul]
  rw [sextic_rat,hn]
  exact ⟨(a:ℚ[X])^2*w,by linear_combination (a:ℚ[X])^2 * hw⟩

theorem cancel_const {u s : ℤ[X]} (h : u.IsPrimitive) {n : ℕ} (hn : n ≠ 0)
    (hd : u ∣ (n:ℤ[X])^2*s) : u ∣ s := by
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ h] at hd ⊢
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast] at hd
  have hi : IsUnit (n:ℚ[X]) := by
    rw [← C_eq_natCast,isUnit_C]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  exact (hi.pow 2).dvd_mul_left.mp hd

theorem divides_when_reduction_zero {u : ℤ[X]} {p : ℕ}
    (hu : u.map (Int.castRingHom (ZMod p)) = 0) : (p:ℤ[X]) ∣ u := by
  rw [← C_eq_natCast,C_dvd_iff_dvd_coeff]
  intro n
  have he := congrArg (fun q : (ZMod p)[X] => q.coeff n) hu
  simp only [coeff_map,coeff_zero] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

theorem primitive_mod {u : ℤ[X]} {p : ℕ} (hu : u.IsPrimitive) (hp : p.Prime) :
    u.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hd := divides_when_reduction_zero h
  rw [← C_eq_natCast] at hd
  have hi := isPrimitive_iff_isUnit_of_C_dvd.mp hu _ hd
  rw [Int.isUnit_iff_natAbs_eq,Int.natAbs_natCast] at hi
  exact hp.ne_one hi

theorem descend {u v : ℤ[X]} {p m : ℕ}
    (hu : u.IsPrimitive) (hp : p ≠ 0) (hm : 0 < m)
    (hv : u ∣ ((p*m:ℕ):ℤ[X])^2 * sextic - v^2)
    (hd : u.map (Int.castRingHom (ZMod p)) ∣ v.map (Int.castRingHom (ZMod p))) :
    Admissible u m := by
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

end X13.LocalSquare

namespace X13.LocalSquare
open Polynomial

/- A common root of u and w is incompatible with a minimal denominator.
Reduce v modulo u. The adjusted cofactor still vanishes at the root,
so if the remainder were nonzero its square would have too small a degree. -/
theorem residue_dvd {k L : Type*} [Field k] [Field L] (e : k[X] →+* L)
    {u v w : k[X]} (hu : u ≠ 0) (hdeg : u.natDegree ≤ 2)
    (he : v^2 + u*w = 0) (eu : e u = 0) (ew : e w = 0) : u ∣ v := by
  have ev : e v = 0 := by
    have h := congrArg e he
    rw [map_add,map_pow,map_mul,eu,zero_mul,add_zero,map_zero] at h
    exact sq_eq_zero_iff.mp h
  let q := v / u
  let r := v % u
  have hr : r + u*q = v := EuclideanDomain.mod_add_div v u
  let b := -w-2*v*q+u*q^2
  have hb : r^2 = u*b := by
    dsimp only [b]
    linear_combination he + (r+v-u*q)*hr
  have eb : e b = 0 := by simp [b,ew,ev,eu]
  by_cases hzero : r = 0
  · exact ⟨q,by rw [hzero,zero_add] at hr;exact hr.symm⟩
  have hbn : b ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    exact hzero (sq_eq_zero_iff.mp hb)
  have db : b.natDegree ≠ 0 := by
    intro h
    have hb0 := eq_C_of_natDegree_le_zero h.le
    have hc : (e.comp C) (b.coeff 0) = 0 := by
      change e (C _) = 0
      rwa [← hb0]
    have h0 := (e.comp C).injective (hc.trans (map_zero (e.comp C)).symm)
    exact hbn (by rw [hb0,h0,map_zero])
  have hlt : r.natDegree < u.natDegree := natDegree_lt_natDegree hzero (degree_mod_lt _ hu)
  have de := congrArg natDegree hb
  rw [natDegree_pow,natDegree_mul hu hbn] at de
  omega

theorem cast_eval {L : Type*} [Field L] {p : ℕ} [CharP L p]
    (x : L) (u : ℤ[X]) :
    eval₂RingHom (ZMod.castHom (dvd_refl p) L) x (u.map (Int.castRingHom (ZMod p))) =
      aeval x u := by
  change eval₂ _ x (u.map _) = _
  rw [eval₂_map,aeval_def]
  congr 1
  exact RingHom.ext_int _ _

theorem exclude_denominator {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible u m → n ≤ m)
    (he : (n:ℤ[X])^2 * sextic - v^2 = u*w)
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
  let f := Int.castRingHom (ZMod p)
  have hpred : (n:(ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast,(CharP.cast_eq_zero_iff (ZMod p) p _).mpr hpn,map_zero]
  have he' : (v.map f)^2 + u.map f * w.map f = 0 := by
    have hm := congrArg (Polynomial.map f) he
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_pow,Polynomial.map_natCast,hpred] at hm
    linear_combination -hm
  have hmod : u.map f ∣ v.map f := by
    apply residue_dvd (eval₂RingHom (ZMod.castHom (dvd_refl p) L) x)
      (primitive_mod hu.1 hp) (natDegree_map_le.trans hu.2) he'
    · exact (cast_eval x u).trans eu
    · exact (cast_eval x w).trans ew
  obtain ⟨m,rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hless : m < p*m := by
    have e := Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    simpa only [one_mul] using e
  exact hless.not_ge (hmin m (descend hu.1 hp.ne_zero hm ⟨w,he⟩ hmod))

end X13.LocalSquare

namespace X13.LocalSquare

open Polynomial

theorem two_cubic {L : Type*} [Field L] {x : L} (h2 : (2:L) = 0)
    (hx : aeval x sextic = 0) {u : ℤ[X]} (hu : Form u) (eu : aeval x u = 0) : False := by
  let _ : CharP L 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  let c : (ZMod 2)[X] := X^3 + X^2 + 1
  have hd : c.natDegree = 3 := by
    unfold c
    compute_degree!
  have hi : Irreducible c := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd];decide
    intro z
    simp only [IsRoot,c,eval_add,eval_one,eval_pow,eval_X]
    fin_cases z <;> decide
  let U := u.map (Int.castRingHom (ZMod 2))
  have hnd : ¬ c ∣ U := by
    intro h
    have h1 := natDegree_le_of_dvd h (primitive_mod hu.1 Nat.prime_two)
    have h2' : U.natDegree ≤ 2 := natDegree_map_le.trans hu.2
    omega
  have hcop : IsCoprime c U := (hi.isCoprime_or_dvd U).resolve_right hnd
  let e := eval₂RingHom (ZMod.castHom (dvd_refl 2) L) x
  have hU : e U = 0 := (cast_eval x u).trans eu
  have hC : e c = 0 := by
    norm_num [sextic,map_ofNat] at hx
    have hX : e X = x := eval₂_X _ _
    simp only [c,map_add,map_pow,map_one,hX]
    apply sq_eq_zero_iff.mp
    linear_combination hx + (-2*x^2-2*x)*h2
  have he := hcop.map e
  rw [hC,hU] at he
  exact (not_isCoprime_zero_zero he)

theorem bad_prime {L : Type*} [Field L] {x : L}
    (hx : aeval x sextic = 0) (hx' : aeval x (derivative sextic) = 0) :
    (2:L) = 0 ∨ ((13:L) = 0 ∧ x=3) := by
  norm_num [sextic,map_ofNat] at hx
  norm_num [sextic,derivative_mul,derivative_pow,map_ofNat] at hx'
  have hbez : (2:L)^3*13 = 0 := by
    linear_combination (300*x^4+416*x^3+54*x^2+252*x+548)*hx +
      (-50*x^5-86*x^4-21*x^3-87*x^2-278*x-111)*hx'
  rcases mul_eq_zero.mp hbez with h | h
  · exact Or.inl (eq_zero_of_pow_eq_zero h)
  right
  refine ⟨h,sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  linear_combination (-6*x^2-6*x)*hx + (x^3-3*x^2+3*x-1)*hx' +
    (2*x^7+2*x^6+4*x^4+6*x^3+x^2+1)*h

theorem eval_div {L : Type*} [Field L] (h13 : (13:L) = 0) {P : ℤ[X]}
    (h : aeval (3:L) P = 0) : (13:ℤ) ∣ eval 3 P := by
  let _ : CharP L 13 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 13)).mpr
    (by simpa using h13)
  have he : ((eval 3 P:ℤ):L) = 0 := by
    have he := eval₂_at_apply (p:=P) (Int.castRingHom L) 3
    rw [show (Int.castRingHom L) 3 = 3 by norm_num] at he
    exact he.symm.trans h
  simpa using (CharP.intCast_eq_zero_iff L 13 _).mp he

theorem thirteen_lift {L : Type*} [Field L]
    {n : ℕ} {u v w : ℤ[X]} (h13 : (13:L)=0) (hn : (n:L) ≠ 0)
    (he : (n:ℤ[X])^2*sextic-v^2=u*w)
    (hu : aeval (3:L) u = 0) (hv : aeval (3:L) v = 0) (hw : aeval (3:L) w = 0) :
    False := by
  obtain ⟨a,ha⟩ := eval_div h13 hu
  obtain ⟨b,hb⟩ := eval_div h13 hv
  obtain ⟨c,hc⟩ := eval_div h13 hw
  have h := congrArg (eval (3:ℤ)) he
  rw [eval_sub,eval_pow,eval_mul,eval_mul,eval_pow,eval_natCast,ha,hb,hc] at h
  norm_num [sextic] at h
  have hd : (13:ℤ) ∣ (n:ℤ)^2*109 := ⟨b^2+a*c,by linarith only [h]⟩
  have hp : Prime (13:ℤ) := by norm_num
  have hn' := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_right (by decide))
  obtain ⟨q,hq⟩ := hn'
  apply hn
  have hh := congrArg (fun z : ℤ => (z:L)) hq
  push_cast at hh
  rw [hh,h13,zero_mul]

end X13.LocalSquare

namespace X13.LocalSquare
open Polynomial

theorem exclude_common {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible u m → n ≤ m)
    (he : (n:ℤ[X])^2 * sextic - v^2 = u*w)
    (hx : aeval x sextic = 0) (eu : aeval x u = 0) (ew : aeval x w = 0) : False := by
  have hdn := exclude_denominator hu hn hmin he eu ew
  have ev : aeval x v = 0 := by
    have hh := congrArg (aeval x) he
    simp only [map_sub,map_mul,map_pow,hx,eu,mul_zero,zero_sub,
      zero_mul,neg_eq_zero,sq_eq_zero_iff] at hh
    exact hh
  have hx' : aeval x (derivative sextic) = 0 := by
    have hd := congrArg derivative he
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_pow] at hd
    have hv := congrArg (aeval x) hd
    simp only [show (2:ℕ)-1=1 by decide,pow_one,map_sub,map_mul,
      map_add,map_natCast,map_pow,eu,ev,ew,hx,mul_zero,zero_mul,
      zero_add,sub_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hdn)
  rcases bad_prime hx hx' with h2|⟨h13,rfl⟩
  · exact two_cubic h2 hx hu eu
  · exact thirteen_lift h13 hdn he eu ev ew

lemma map_eval {R S : Type*} [CommRing R] [CommRing S] (r : R)
    (q : R →+* S) (u : ℤ[X]) : aeval (q r) u = q (aeval r u) := by
  rw [aeval_def,aeval_def,hom_eval₂]
  rw [RingHom.ext_int (q.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

theorem local_coprime {R : Type*} [CommRing R] {θ : R}
    (ht : aeval θ sextic = 0) {n : ℕ} {u v w : ℤ[X]}
    (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible u m → n ≤ m)
    (he : (n:ℤ[X])^2 * sextic - v^2 = u*w) :
    IsCoprime (aeval θ u) (aeval θ w) := by
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ h
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  have h1 : aeval (q θ) sextic = 0 := (map_eval θ q sextic).trans (by rw [ht,map_zero])
  apply exclude_common hu hn hmin he h1
  · refine (map_eval θ q _).trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem M).mp
      (le_sup_left.trans hm))
  · refine (map_eval θ q _).trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem M).mp
      (le_sup_right.trans hm))

theorem unit_square {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] {θ : R}
    (ht : aeval θ sextic = 0) {u : ℤ[X]} {v : ℚ[X]} (hp : Pair u v) :
    ∃ ε : Rˣ, ∃ α : R, aeval θ u = (ε:R)*α^2 := by
  classical
  have H := admissible_exists hp
  obtain ⟨hn,V,W,he⟩ := Nat.find_spec H
  have hcop := local_coprime ht hp.1 hn (fun _ h => Nat.find_min' H h) he
  have hprod : aeval θ u * -aeval θ W = (aeval θ V)^2 := by
    have he' := congrArg (aeval θ) he
    simp only [map_sub,map_pow,map_mul,ht,mul_zero,zero_sub] at he'
    rw [mul_neg,← he',neg_neg]
  obtain ⟨α,ε,hε⟩ :=
    exists_associated_pow_of_mul_eq_pow' hcop.neg_right hprod
  exact ⟨ε,α,by rw [mul_comm];exact hε.symm⟩

end X13.LocalSquare

namespace X13

open Polynomial NumberField

theorem square_ideal {K : Type*} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {θ : 𝓞 K} (hmin : minpoly ℚ (θ : K) = F)
    {u : ℤ[X]} {v : ℚ[X]} (hp : Pair u v) :
    ∃ ε : (𝓞 K)ˣ, ∃ α : 𝓞 K, aeval θ u = (ε : 𝓞 K) * α^2 := by
  apply LocalSquare.unit_square _ hp
  have h0 : aeval (θ : K) F = 0 := by rw [← hmin]; exact minpoly.aeval ℚ _
  rw [← LocalSquare.sextic_rat] at h0
  change aeval (θ : K) (LocalSquare.sextic.map (algebraMap ℤ ℚ)) = 0 at h0
  rw [aeval_map_algebraMap] at h0
  have ht := LocalSquare.map_eval θ (algebraMap (𝓞 K) K) LocalSquare.sextic
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_zero,← ht]
  exact h0

end X13
