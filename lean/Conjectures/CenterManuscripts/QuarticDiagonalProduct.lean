import Mathlib
import Conjectures.CenterManuscripts.QuarticProductRigidity

/- SPDX-License-Identifier: Apache-2.0
Adapted from our earlier Goldbach proofs
Conjectures.CenterManuscripts.QuarticProductRigidity
SHA-256 63d298d7f0950df886bd2e04f4b357dba828dfa4973cd051f8a9ece3963e2f76
and Conjectures.CenterManuscripts.QuarticLaurentNormalization
SHA-256 aa18cf780ae85718c8e56bcbd34b4177e0d0b1185a9c08f95f88b5f2cd89bee2.
The chart, moving section and inverse-coordinate arguments are adapted
to a diagonal polynomial. The critical-fibre transfer and arbitrary
arity theorem extend the paired-square case of Integer representatives
on plane quartics, Hexagon 2612.07423v1, Corollary 3.4. -/

/-! Product rigidity in all arities. Use the Laurent chart and monomial
test from QuarticProductRigidity. The replacement for the conic argument
is contact along infinitesimal arcs at a critical double fibre. -/

noncomputable section
namespace Ramified
open Mix LaurentMix Polynomial

variable {K : Type} [Field K]

def rad {R : Type} [CommRing R] {r : ℕ} (d : Fin r → ℕ) (z : Fin r → R) : R :=
  ∑ j, (z j)^(d j)

structure Model (K A : Type) [Field K] [CommRing A] [Algebra K A] (r : ℕ) where
  x : A
  y : A
  c : A
  z : Fin r → A
  P : Polynomial K
  d : Fin r → ℕ
  hc : c=aeval (rad d z) P
  gen : ∀ P : A → Prop, (∀ k, P (algebraMap K A k)) → P x → P y → (∀ j, P (z j)) →
    (∀ a b, P a → P b → P (a+b)) → (∀ a b, P a → P b → P (a*b)) → ∀ a, P a
  points : ∀ (D : Type) [CommRing D] [Algebra K D] (v : D), IsUnit v →
    ∀ w : Fin r → D, ∃ f : A →ₐ[K] D, (∀ j, f (z j)=w j) ∧
      f x*v=(v-2)^2*(1+f c*(v-2)) ∧ f y*v=(v-2)^4

namespace Model
variable {K A D : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ} (s : Model K A r)

lemma determine [CommRing D] [Algebra K D] (f g : A →ₐ[K] D)
    (x : f s.x=g s.x) (y : f s.y=g s.y) (z : ∀ j, f (s.z j)=g (s.z j)) : f=g := by
  apply AlgHom.ext
  exact s.gen (fun a => f a=g a) (fun k => by rw [f.commutes,g.commutes]) x y z
    (fun a b ha hb => by rw [map_add,map_add,ha,hb])
    (fun a b ha hb => by rw [map_mul,map_mul,ha,hb])

lemma coefficient [CommRing D] [Algebra K D] (f : A →ₐ[K] D) :
    f s.c=aeval (rad s.d (fun j => f (s.z j))) s.P := by
  rw [s.hc]
  simp only [← aeval_algHom_apply,rad,map_pow,map_sum]

lemma match_point [Field D] [Algebra K D] (f g : A →ₐ[K] D) (v : D) (nv : v ≠ 0)
    (z : ∀ j, f (s.z j)=g (s.z j))
    (fx : f s.x*v=(v-2)^2*(1+f s.c*(v-2))) (fy : f s.y*v=(v-2)^4)
    (gx : g s.x*v=(v-2)^2*(1+g s.c*(v-2))) (gy : g s.y*v=(v-2)^4) : f=g := by
  have eq : f s.c=g s.c := by rw [s.coefficient,s.coefficient];simp only [z]
  rw [eq] at fx
  exact s.determine f g (mul_right_cancel₀ nv (fx.trans gx.symm)) (mul_right_cancel₀ nv (fy.trans gy.symm)) z

variable {F B C : Type} [Field F] [Algebra K F]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

lemma specialize [CommRing D] [Algebra F D] [Algebra K D] [IsScalarTower K F D]
    (V : D) (W : Fin r → D)
    (ev : ∀ v : F, v ≠ 0 → ∀ w : Fin r → F, ∃ ψ : D →ₐ[F] F, ψ V=v ∧ ∀ i, ψ (W i)=w i)
    (q : A →ₐ[K] D) (z : ∀ i, q (s.z i)=W i)
    (x : q s.x*V=(V-2)^2*(1+q s.c*(V-2))) (y : q s.y*V=(V-2)^4)
    (g : A →ₐ[K] F) (v : F) (nv : v ≠ 0)
    (gx : g s.x*v=(v-2)^2*(1+g s.c*(v-2))) (gy : g s.y*v=(v-2)^4) :
    ∃ ψ : D →ₐ[F] F, ψ V=v ∧ ∀ a, ψ (q a)=g a := by
  obtain ⟨ψ,t,j⟩ := ev v nv (fun i => g (s.z i))
  refine ⟨ψ,t,?_⟩
  suffices eq : (ψ.restrictScalars K).comp q=g from DFunLike.congr_fun eq
  apply s.match_point _ _ v nv _ _ _ gx gy
  · intro i
    change ψ (q (s.z i))=g (s.z i)
    rw [z,j]
  · simpa only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat,t] using! congrArg ψ x
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,t] using! congrArg ψ y

variable [IsDomain A] [Algebra A F] [IsFractionRing A F] [IsScalarTower K A F]

/-- Evaluate the two-coordinate mixing operation at a generic point and
a moving point. The lifted unit is a monomial on the moving chart. -/
lemma moving (e : A ≃ₐ[K] TensorProduct K B C)
    (u : F) (nu : u ≠ 0) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4) :
    ∃ a : F, ∃ d : ℤ, a*u^d=u ∧
      ∀ (h : A →ₐ[K] K) (v : K), v ≠ 0 →
        h s.x*v=(v-2)^2*(1+h s.c*(v-2)) → h s.y*v=(v-2)^4 →
        let b := a*(algebraMap K F v)^d
        algebraMap A F (sectionAt e h s.x)*b=(b-2)^2*(1+algebraMap A F (sectionAt e h s.c)*(b-2)) ∧
        algebraMap A F (sectionAt e h s.y)*b=(b-2)^4 := by
  apply using_chart F (Fin r)
  intro D _ _ _ _ V W nv ev unit
  let _ : Algebra K D := ((algebraMap F D).comp (algebraMap K F)).toAlgebra
  let _ : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom K A F
  let p := (IsScalarTower.toAlgHom K F D).comp j
  obtain ⟨q,z,x,y⟩ := s.points D V nv W
  let m := merge e p q
  have sp := s.specialize V W ev q z x y
  obtain ⟨δ,dv,diag⟩ := sp j u nu hx hy
  have fix (ψ : D →ₐ[F] F) (w : A) : ψ (p w)=j w := ψ.commutes _
  have id : (δ.restrictScalars K).comp m=j := by
    apply Mix.determine e
    · intro b
      change δ (merge e p q (left e b))=_
      rw [ml,fix]
    · intro c
      change δ (merge e p q (right e c))=_
      rw [mr,diag]
  have sec (a : A) : δ (m a)=algebraMap A F a := DFunLike.congr_fun id a
  have im : Function.Injective m := fun a b ab => IsFractionRing.injective A F
    ((sec a).symm.trans ((congrArg δ ab).trans (sec b)))
  obtain ⟨b,hb,db,bx,by'⟩ := lift_unit (FractionRing D) m.toRingHom im δ.toRingHom sec
    u nu mu mi s.x s.y s.c hx hy
  change δ b=u at db
  change m s.x*b=(b-2)^2*(1+m s.c*(b-2)) at bx
  change m s.y*b=(b-2)^4 at by'
  obtain ⟨a,d,f⟩ := unit b hb
  refine ⟨a,d,by rw [← dv,← f,db,dv],?_⟩
  intro h v vn vx vy
  have nn : algebraMap K F v ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr vn
  obtain ⟨ψ,t,rh⟩ := sp ((Algebra.ofId K F).comp h) (algebraMap K F v) nn
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat] using! congrArg (algebraMap K F) vx)
    (by simpa only [map_mul,map_pow,map_sub,map_ofNat] using! congrArg (algebraMap K F) vy)
  have id' : (ψ.restrictScalars K).comp m=j.comp (sectionAt e h) := by
    apply Mix.determine e
    · intro l
      change ψ (merge e p q (left e l))=j (sectionAt e h (left e l))
      rw [ml,fix,section_left]
    · intro l
      change ψ (merge e p q (right e l))=j (sectionAt e h (right e l))
      rw [mr,rh,section_right,j.commutes];rfl
  have val (l : A) : ψ (m l)=algebraMap A F (sectionAt e h l) := DFunLike.congr_fun id' l
  constructor
  · simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat,val,f,t] using congrArg ψ bx
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,val,f,t] using congrArg ψ by'


end Model
namespace Model
variable {K A D E B C : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ} (s : Model K A r)
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (e : A ≃ₐ[K] TensorProduct K B C)
    [CommRing D] [Algebra K D] [CommRing E] [Algebra K E]

def Over (h : A →ₐ[K] D) (v : K) : Prop :=
  let b := algebraMap K D v
  h s.x*b=(b-2)^2*(1+h s.c*(b-2)) ∧ h s.y*b=(b-2)^4

lemma over_point (v : K) (nv : v ≠ 0) (z : Fin r → D) :
    ∃ h : A →ₐ[K] D, (∀ j, h (s.z j)=z j) ∧ s.Over h v := by
  obtain ⟨h,g,x,y⟩ := s.points D _ ((isUnit_iff_ne_zero.mpr nv).map (algebraMap K D)) z
  exact ⟨h,g,x,y⟩

lemma over_map (l : D →ₐ[K] E) {h : A →ₐ[K] D} {v : K} (o : s.Over h v) :
    s.Over (l.comp h) v := by
  constructor
  · simpa only [map_mul,map_pow,map_one,map_add,map_sub,map_ofNat,AlgHom.comp_apply,
      AlgHom.commutes] using congrArg l o.1
  · simpa only [map_mul,map_pow,map_sub,map_ofNat,AlgHom.comp_apply,AlgHom.commutes]
      using congrArg l o.2

lemma over_inj (l : D →ₐ[K] E) (il : Function.Injective l) {h : A →ₐ[K] D} {v : K}
    (o : s.Over (l.comp h) v) : s.Over h v := by
  constructor <;> apply il <;>
    simp only [map_mul,map_pow,map_one,map_add,map_sub,map_ofNat,AlgHom.commutes]
  · exact o.1
  · exact o.2

lemma over_ext {f g : A →ₐ[K] D} {v : K} (nv : v ≠ 0) (e : s.Over f v) (l : s.Over g v)
    (z : ∀ j, f (s.z j)=g (s.z j)) : f=g := by
  have c : f s.c=g s.c := by rw [s.coefficient,s.coefficient];simp only [z]
  have h := (isUnit_iff_ne_zero.mpr nv).map (algebraMap K D)
  exact s.determine _ _ (h.mul_right_cancel (by rw [e.1,c,l.1]))
    (h.mul_right_cancel (e.2.trans l.2.symm)) z

lemma push (p q : A →ₐ[K] D) (l : D →ₐ[K] E) :
    l.comp (merge e p q) = merge e (l.comp p) (l.comp q) := by
  apply Mix.determine e
  · intro b;rw [ml,AlgHom.comp_apply,ml];rfl
  · intro c;rw [mr,AlgHom.comp_apply,mr];rfl

lemma undo (p q : A →ₐ[K] D) : merge e p (merge e q p)=p := by
  apply Mix.determine e
  · exact ml e p _
  · intro c;rw [mr,mr]

def Horizontal : Prop := ∀ (h : A →ₐ[K] K) (v : K), v ≠ 0 → s.Over h v → s.Over (sectionAt e h) v

/-- The pointwise identity extends to all test rings, including truncated
polynomial rings. Interpolate only in the free coordinates of the moving point. -/
lemma extend [Infinite K] [IsDomain A] (h : s.Horizontal e) (p q : A →ₐ[K] D)
    {v : K} (nv : v ≠ 0) (g : s.Over q v) : s.Over (merge e p q) v := by
  let R := MvPolynomial (Fin r) A
  let j := IsScalarTower.toAlgHom K A R
  obtain ⟨Q,z,w⟩ := s.over_point v nv (MvPolynomial.X : Fin r → R)
  let f := merge e j Q
  let ea (x : Fin r → A) := (MvPolynomial.aeval (R:=A) x).restrictScalars K
  let S := Set.range (algebraMap K A)
  have inf : S.Infinite := Set.infinite_range_of_injective (algebraMap K A).injective
  have check (x : Fin r → A) (hx : x ∈ Set.univ.pi (fun _ => S)) :
      s.Over ((ea x).comp f) v := by
    choose y hy using fun i => (show ∃ k : K, algebraMap K A k=x i from hx i (Set.mem_univ i))
    obtain ⟨a,b,c⟩ := s.over_point v nv y
    have t : (ea x).comp Q=(Algebra.ofId K A).comp a := by
      apply s.over_ext nv (s.over_map (ea x) w) (s.over_map _ c)
      intro i
      rw [AlgHom.comp_apply,z,AlgHom.comp_apply,b]
      change MvPolynomial.aeval (R:=A) x (MvPolynomial.X i)=algebraMap K A (y i)
      rw [MvPolynomial.aeval_X,hy]
    have jj : (ea x).comp j=AlgHom.id K A :=
      AlgHom.ext (fun a => (MvPolynomial.aeval (R:=A) x).commutes a)
    unfold f
    rw [push,jj,t]
    exact h a v nv c
  have test (a b : R) (eq : ∀ x ∈ Set.univ.pi (fun _ : Fin r => S), ea x a=ea x b) : a=b :=
    MvPolynomial.funext_set _ (fun _ => inf) eq
  have good : s.Over f v := by
    constructor <;> apply test <;> intro x hx <;>
      simp only [map_mul,map_pow,map_one,map_add,map_sub,map_ofNat] <;> rw [(ea x).commutes]
    · exact (check x hx).1
    · exact (check x hx).2
  let l : R →ₐ[K] D := {
    toRingHom := MvPolynomial.eval₂Hom p.toRingHom (fun i => q (s.z i))
    commutes' := by
      intro k
      rw [IsScalarTower.algebraMap_apply K A R]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (p.commutes k) }
  have lj : l.comp j=p := AlgHom.ext (fun a => MvPolynomial.eval₂Hom_C _ _ a)
  have lq : l.comp Q=q := by
    apply s.over_ext nv (s.over_map l w) g
    intro i
    rw [AlgHom.comp_apply,z]
    exact MvPolynomial.eval₂_X _ _ _
  have out := s.over_map l good
  unfold f at out
  rwa [push,lj,lq] at out


/-- A collision with distinct slopes in the parameter coordinate. -/
structure Crossing (k v w : K) : Prop where
  nv : v ≠ 0
  nw : w ≠ 0
  x : (v-2)^2*(1+k*(v-2))*w=(w-2)^2*(1+k*(w-2))*v
  y : (v-2)^4*w=(w-2)^4*v
  slope : (v-2)^3*w-(w-2)^3*v ≠ 0

lemma switch {k v w : K} (g : Crossing k v w) {f : A →ₐ[K] D} (h : s.Over f v)
    (c : f s.c=algebraMap K D k) : s.Over f w := by
  let j := algebraMap K D
  have u := (isUnit_iff_ne_zero.mpr g.nv).map j
  have a := h.1
  rw [c] at a
  constructor <;> apply u.mul_left_cancel
  · have t := congrArg j g.x
    simp only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat] at t
    rw [c]
    unfold j at *
    linear_combination algebraMap K D w*a + t
  · have t := congrArg j g.y
    simp only [map_mul,map_pow,map_sub,map_ofNat] at t
    unfold j at *
    linear_combination algebraMap K D w*h.2 + t

lemma lock {k v w : K} (g : Crossing k v w) {f : A →ₐ[K] D} (h : s.Over f v)
    (l : s.Over f w) : f s.c=algebraMap K D k := by
  let j := algebraMap K D
  have t := congrArg j g.x
  have u := (isUnit_iff_ne_zero.mpr g.slope).map j
  apply u.mul_left_cancel
  simp only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat] at t ⊢
  unfold j at *
  linear_combination -(algebraMap K D w)*h.1 + algebraMap K D v*l.1 - t

lemma crossing [CharZero K] [IsAlgClosed K] (k : K)
    (good : ∀ n : ℕ, n ≤ 3 → 4*k ≠ n) : ∃ v w, Crossing k v w := by
  have nk : k ≠ 0 := by intro z;apply good 0 (by decide);simp [z]
  let a := 2*k-1
  have na : a ≠ 0 := by
    intro z
    apply good 2 (by decide)
    push_cast
    unfold a at z
    linear_combination 2*z
  obtain ⟨b,b2⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*a^2) (by decide : 0<2)
  let r := (1+b)/(2*a)
  have p : a*(r^2+1)=r := by
    unfold r
    field_simp
    linear_combination b2
  have nr : r ≠ 0 := by intro z;simp [z,na] at p
  have r1 : r ≠ 1 := by
    intro z
    apply good 3 (by decide)
    push_cast
    rw [z] at p
    unfold a at p
    linear_combination p
  have rn : r ≠ -1 := by
    intro z
    apply good 1 (by decide)
    push_cast
    rw [z] at p
    unfold a at p
    linear_combination p
  let t := -(1+r)/(k*r)
  have tr : t*(k*r)= -(1+r) := div_mul_cancel₀ _ (mul_ne_zero nk nr)
  have nt : t ≠ 0 := by intro z;apply rn;rw [z] at tr;linear_combination tr
  let v := t+2
  let w := r*t+2
  have m : w = v*r^4 := by
    apply mul_left_cancel₀ nk
    unfold w v
    unfold a at p
    linear_combination (1-r^3)*tr - (r^2-1)*p
  have vw : v ≠ w := by
    intro h
    apply r1
    apply mul_right_cancel₀ nt
    unfold v w at h
    linear_combination -h
  have nv : v ≠ 0 := by intro z;apply vw;rw [m,z,zero_mul]
  have nw : w ≠ 0 := by rw [m];exact mul_ne_zero nv (pow_ne_zero _ nr)
  have tv : v-2=t := add_sub_cancel_right _ _
  have tw : w-2=r*t := add_sub_cancel_right _ _
  refine ⟨v,w,nv,nw,?_,?_,?_⟩
  · rw [tv,tw,m]
    linear_combination v*t^2*r^2*(r-1)*tr
  · rw [tv,tw,m];ring
  · rw [tv,tw,m]
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero nv (pow_ne_zero 3 nt)) (pow_ne_zero 3 nr))
      (sub_ne_zero.mpr r1) using 1
    ring


structure Order (P : Polynomial K) (m : ℕ) (Q : Polynomial K) : Prop where
  pos : 0 < m
  eq : P - Polynomial.C (P.eval 0) = X^m * Q
  unit : Q.eval 0 ≠ 0

lemma order_of {P : Polynomial K} (h : 0 < P.natDegree) :
    ∃ m Q, Order P m Q := by
  have ne : P - Polynomial.C (P.eval 0) ≠ 0 := by
    intro e
    have l := congrArg natDegree e
    simp only [natDegree_sub_C,natDegree_zero] at l
    omega
  obtain ⟨q,eq,dd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ ne 0
  simp only [map_zero,sub_zero] at eq dd
  refine ⟨_,q,(rootMultiplicity_pos ne).mpr (by simp [IsRoot.def]),eq,?_⟩
  rwa [X_dvd_iff,coeff_zero_eq_eval_zero] at dd

lemma rad_map {d : Fin r → ℕ} (z : Fin r → D) (l : D →ₐ[K] E) :
    l (rad d z) = rad d (fun j => l (z j)) := by simp only [rad,map_sum,map_pow]

lemma order_eval {P Q : Polynomial K} {m : ℕ} (o : Order P m Q) (x : D) :
    aeval x P-algebraMap K D (P.eval 0)=x^m*aeval x Q := by
  simpa only [map_sub,map_mul,map_pow,aeval_C,aeval_X] using congrArg (aeval x) o.eq

lemma eval_zero' (Q : Polynomial K) :
    aeval (0:D) Q=algebraMap K D (Q.eval 0) := by
  rw [aeval_def,eval₂_at_zero,← coeff_zero_eq_eval_zero]

lemma rad_zero {d : Fin r → ℕ} (de : ∀ j, 2 ≤ d j) :
    rad d (fun _ => (0:D))=0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact zero_pow (by have := de i;omega : d i ≠ 0)

variable [IsDomain A]

lemma vanish {P Q : Polynomial K} {m : ℕ} (o : Order P m Q) (h : A →ₐ[K] K) (x : A)
    (z : h x=0) (eq : aeval x P=algebraMap K A (P.eval 0)) : x=0 := by
  have u : aeval x Q ≠ 0 := by
    intro l
    apply o.unit
    have t := congrArg h l
    rw [← aeval_algHom_apply,z,eval_zero',map_zero] at t
    exact t
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((order_eval o x).symm.trans
    (sub_eq_zero.mpr eq))).resolve_right u)

omit [IsDomain A] in
lemma lift_order {P Q : Polynomial K} {m : ℕ} (o : Order P m Q) (x : Polynomial A)
    (h : X^2 ∣ x) : X^(2*m) ∣ aeval x P-algebraMap K (Polynomial A) (P.eval 0) := by
  rw [order_eval o,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h m) _

lemma reflect_order {P Q : Polynomial K} {m : ℕ} (o : Order P m Q) (x : Polynomial A)
    (z : eval 0 x=0) (h : X^(2*m) ∣ aeval x P-algebraMap K (Polynomial A) (P.eval 0)) :
    eval 0 (derivative x)=0 := by
  have nd : ¬ X ∣ aeval x Q := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    let l := (aeval (R:=A) (0:A)).restrictScalars K
    change l (aeval x Q) ≠ 0
    have lx : l x=0 := z
    rw [← aeval_algHom_apply,lx,eval_zero']
    exact (map_ne_zero_iff _ (algebraMap K A).injective).mpr o.unit
  rw [order_eval o] at h
  have m2 := prime_X.pow_dvd_of_dvd_mul_right _ nd h
  obtain ⟨y,rfl⟩ := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero] : x.coeff 0=0)
  rw [two_mul,pow_add,mul_pow] at m2
  have my := (mul_dvd_mul_iff_left (pow_ne_zero m (X_ne_zero (R:=A)))).mp m2
  have div := prime_X.dvd_of_dvd_pow ((dvd_pow_self _ o.pos.ne').trans my)
  rw [X_dvd_iff,coeff_zero_eq_eval_zero] at div
  simp [derivative_mul,div]


omit [IsDomain A] in
lemma jet {n : ℕ} (q : A →ₐ[K] Polynomial A) (k : K) :
    (Ideal.Quotient.mkₐ K (Ideal.span ({X^n} : Set (Polynomial A)))).comp q s.c =
      algebraMap K _ k ↔ X^n ∣ q s.c-algebraMap K (Polynomial A) k := by
  let I := Ideal.span ({X^n} : Set (Polynomial A))
  let j := Ideal.Quotient.mkₐ K I
  change j (q s.c)=algebraMap K _ k ↔ _
  rw [← j.commutes,← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- First mix the arc with a constant to bring its centre back to the
vertex. That arc stays at the double fibre up to order twice the
multiplicity. Mixing back forces the same order on the original arc. -/
lemma transfer [Infinite K] (o : s.Horizontal e)
    {v w : K} (g : Crossing (s.P.eval 0) v w) (h : A →ₐ[K] K)
    (hz : ∀ j, h (s.z j)=0)
    (de : ∀ j, 2 ≤ s.d j)
    {Q : Polynomial K} {m : ℕ} (ord : Order s.P m Q) (q : A →ₐ[K] Polynomial A)
    (a : s.Over q v) (init : ∀ b, eval 0 (q b)=sectionAt e h b) :
    X^(2*m) ∣ q s.c-algebraMap K (Polynomial A) (s.P.eval 0) := by
  let f := (Algebra.ofId K (Polynomial A)).comp h
  let l := merge e f q
  let j := (aeval (R:=A) (0:A)).restrictScalars K
  have start : j.comp l=(Algebra.ofId K A).comp h := by
    unfold l
    rw [push]
    apply Mix.determine e
    · intro b;rw [ml,AlgHom.comp_apply]
      exact j.commutes _
    · intro c;rw [mr,AlgHom.comp_apply]
      exact (init _).trans (section_right e h c)
  have dl : X^2 ∣ rad s.d (fun i => l (s.z i)) := by
    apply Finset.dvd_sum
    intro i _
    have d : X ∣ l (s.z i) := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      change (j.comp l) (s.z i)=0
      rw [start,AlgHom.comp_apply,hz,map_zero]
    exact (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow _ (de i))
  have hdl : X^(2*m) ∣ l s.c-algebraMap K (Polynomial A) (s.P.eval 0) := by
    rw [s.coefficient]
    exact lift_order ord _ dl
  let ρ := Ideal.Quotient.mkₐ K (Ideal.span ({X^(2*m)} : Set (Polynomial A)))
  have c : (ρ.comp l) s.c=algebraMap K _ (s.P.eval 0) := (s.jet _ _).mpr hdl
  have second := s.switch g (s.over_map ρ (s.extend e o f q g.nv a)) c
  have back := s.extend e o (ρ.comp q) _ g.nw second
  rw [← push,undo] at back
  exact (s.jet _ _).mp (s.lock g (s.over_map ρ a) back)

omit [IsDomain A] in
lemma axis (d : Fin r → ℕ) (a : Fin r → A) (i : Fin r) :
    eval 0 (derivative (rad d (fun j => Polynomial.C (a j) + if j=i then X else 0))) =
      (d i:A)*(a i)^(d i-1) := by
  unfold rad
  rw [map_sum,eval_finsetSum,Finset.sum_eq_single i]
  · simp [derivative_pow]
  · intro j _ ne
    simp [ne,derivative_pow]
  · simp

lemma trivial [Infinite K] [CharZero A]
    (o : s.Horizontal e) {v w : K} (g : Crossing (s.P.eval 0) v w)
    (de : ∀ j, 2 ≤ s.d j) (dp : 0 < s.P.natDegree) :
    Function.Surjective (algebraMap K B) := by
  obtain ⟨h,hz,hv⟩ := s.over_point v g.nv (fun _ => (0:K))
  have hc : h s.c=algebraMap K K (s.P.eval 0) := by
    rw [s.coefficient]
    simpa only [hz,rad_zero de] using (eval_zero' (D:=K) s.P)
  let p := sectionAt e h
  have pv : s.Over p v := o h v g.nv hv
  have pc := s.lock g pv (o h w g.nw (s.switch g hv hc))
  let a := fun j => p (s.z j)
  obtain ⟨m,Q,ord⟩ := order_of dp
  have za : rad s.d a=0 := by
    apply vanish ord h
    · rw [rad_map]
      simp only [a,p,anchor,hz,rad_zero de]
    · rw [s.coefficient] at pc
      exact pc
  have fixed (i) : a i=0 := by
    let z (j) := Polynomial.C (a j) + if j=i then X else 0
    obtain ⟨q,hq,oq⟩ := s.over_point v g.nv z
    let j := (aeval (R:=A) (0:A)).restrictScalars K
    have eq : j.comp q=p := by
      apply s.over_ext g.nv (s.over_map j oq) pv
      intro b
      rw [AlgHom.comp_apply,hq]
      change eval 0 (z b)=a b
      by_cases bi : b=i <;> simp [z,bi]
    have tt := s.transfer e o g h hz de ord q oq (DFunLike.congr_fun eq)
    rw [s.coefficient] at tt
    simp only [hq] at tt
    have rz : eval 0 (rad s.d z)=0 := by
      change j (rad s.d z)=0
      rw [rad_map]
      have t (i) : j (z i)=a i := by rw [← hq];exact DFunLike.congr_fun eq _
      simpa only [t] using za
    have l := reflect_order ord _ rz tt
    rw [axis] at l
    have dn : (s.d i:A) ≠ 0 := Nat.cast_ne_zero.mpr (by have := de i;omega)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp l).resolve_left dn)
  have pr : p=(Algebra.ofId K A).comp h := by
    apply s.over_ext g.nv pv (s.over_map _ hv)
    intro i
    rw [AlgHom.comp_apply,hz,map_zero]
    exact fixed i
  exact trivial_left e h (DFunLike.congr_fun pr)


variable [CharZero K] [IsAlgClosed K]

omit [IsDomain A] in
lemma test_value (hr : 0 < r) (de : ∀ j, 2 ≤ s.d j) (dp : 0 < s.P.natDegree) :
    ∃ h : A →ₐ[K] K, s.Over h (-1/7) ∧ s.Over h (16*(-1/7)) := by
  have dg : (s.P - Polynomial.C (7/10)).degree ≠ 0 := by
    exact ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_sub_C];exact dp))
  obtain ⟨a,t⟩ := IsAlgClosed.exists_aeval_eq_zero K _ dg
  rw [map_sub,aeval_C,sub_eq_zero] at t
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨y,b⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < s.d i by have := de i;omega)
  obtain ⟨h,z,v⟩ := s.over_point (-1/7) (by norm_num) (fun j => if j=i then y else 0)
  have ra : rad s.d (fun j => h (s.z j))=a := by
    unfold rad
    rw [Finset.sum_eq_single i]
    · simpa only [z,ite_true] using b
    · intro j _ n
      simp only [z,n,ite_false]
      exact zero_pow (by have := de j;omega : s.d j ≠ 0)
    · simp
  refine ⟨h,v,s.switch (k:=7/10) ?_ v ?_⟩
  · constructor <;> norm_num
  · rw [s.coefficient,ra,t]

variable {F : Type} [Field F] [Algebra K F] [Algebra A F] [IsFractionRing A F] [IsScalarTower K A F]

omit [IsAlgClosed K] in
lemma orient (u : F) (ht : Transcendental K u) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4)
    (h : A →ₐ[K] K) (n : s.Over h (-1/7)) (k : s.Over h (16*(-1/7))) :
    sectionAt e h s.y=s.y ∨ s.Horizontal e := by
  obtain ⟨a,d,base,m⟩ := s.moving e u ht.ne_zero mu mi hx hy
  have l := m h (-1/7) (by norm_num) n.1 n.2
  have r := m h (16*(-1/7)) (by norm_num) k.1 k.2
  let j := IsScalarTower.toAlgHom K A F
  have inj : Function.Injective j := IsFractionRing.injective _ _
  rcases collision ht (-1/7) (by norm_num) a _ d base l.2 r.2 with ⟨hd,ha⟩|⟨hd,ha⟩
  · left
    have y := l.2
    rw [hd,zpow_zero,mul_one,ha] at y
    exact inj (mul_right_cancel₀ ht.ne_zero (y.trans hy.symm))
  right
  intro b v nv t
  have w := m b v nv t.1 t.2
  apply s.over_inj j inj
  simpa only [hd,zpow_one,ha,one_mul] using! w

include e in
theorem indecomposable [CharZero A] (hr : 0 < r) (de : ∀ j, 2 ≤ s.d j) (dp : 0 < s.P.natDegree)
    (good : ∀ n : ℕ, n ≤ 3 → 4*s.P.eval 0 ≠ n)
    (u : F) (ht : Transcendental K u) (mu : IsIntegral A u) (mi : IsIntegral A u⁻¹)
    (hx : algebraMap A F s.x*u=(u-2)^2*(1+algebraMap A F s.c*(u-2)))
    (hy : algebraMap A F s.y*u=(u-2)^4) :
    Function.Surjective (algebraMap K B) ∨ Function.Surjective (algebraMap K C) := by
  obtain ⟨h,n,k⟩ := s.test_value hr de dp
  obtain ⟨v,w,g⟩ := crossing _ good
  rcases s.orient e u ht mu mi hx hy h n k with y|b
  · rcases s.orient (turn e) u ht mu mi hx hy h n k with z|c
    · have eq := sections e h s.y
      rw [z,y] at eq
      rw [eq,← IsScalarTower.algebraMap_apply] at hy
      exfalso
      apply ht
      let P : Polynomial K := (Polynomial.X-2)^4-Polynomial.C (h s.y)*Polynomial.X
      refine ⟨P,?_,?_⟩
      · intro zp
        have j := congrArg (eval 0) zp
        norm_num [P,eval_ofNat] at j
      · change aeval u P=0
        simp only [P,map_sub,map_pow,map_ofNat,aeval_X,map_mul,aeval_C,hy,sub_self]
    · exact Or.inr (s.trivial (turn e) c g de dp)
  · exact Or.inl (s.trivial e b g de dp)

end Model

end Ramified

namespace Ramified
open MvPolynomial LaurentMix InverseChart
variable {K F I : Type} [Field K] [Field F] [Algebra K F] {r : ℕ}

omit [Algebra K F] in
lemma test [CharZero K] (D : MvPolynomial (Option I) K)
    (e : 4*eval (fun _ => 0) D ≠ 2)
    (φ : MvPolynomial (Option I) K →+* F) (inj : Function.Injective φ)
    (x y : F)
    (hx : (φ (X none)-2)^2*(1+φ D*(φ (X none)-2))=x*φ (X none))
    (hy : (φ (X none)-2)^4=y*φ (X none)) :
    x^3-(φ D)^3*y^2-2*φ D*x*y ≠ 0 := by
  intro h
  let u : MvPolynomial (Option I) K := X none
  let a := (u-2)^2*(1+D*(u-2))
  let b := (u-2)^4
  have eq : a^3-D^3*b^2*u-2*D*a*b*u=0 := by
    apply inj
    simp only [a,b,u,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_zero,hx,hy]
    linear_combination φ (X none)^3*h
  have j := congrArg (eval (fun _ => (0:K))) eq
  have nz : 1+eval (fun _ => 0) D*(0-2) ≠ 0 := by
    intro q
    apply e
    linear_combination -2*q
  simp only [a,b,u,map_sub,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,eval_X,
    mul_zero,sub_zero] at j
  exact pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) nz) j

lemma eval_param (A : Subalgebra K F) (P : Polynomial K) (d : Fin r → ℕ) (z : Fin r → A) :
    (Polynomial.aeval (rad d z) P).val=Polynomial.aeval (rad d (fun i => (z i).val)) P := by
  change A.val (Polynomial.aeval (rad d z) P)=_
  rw [← Polynomial.aeval_algHom_apply,Model.rad_map]
  rfl

def realize (inc : MvPolynomial (Option (Fin r)) K →+* F) (inj : Function.Injective inc)
    (sc : ∀ k, inc (C k) = algebraMap K F k)
    {A B : Subalgebra K F} (le : A ≤ B)
    (hb : B = Algebra.adjoin K (insert (inc (X none))
      (insert (inc (X none))⁻¹ (Set.range fun j => inc (X (some j))))))
    (u : B) (hu : u.val = inc (X none))
    (x y c : A) (z : Fin r → A) (hz : ∀ j, (z j).val = inc (X (some j)))
    (P : Polynomial K) (d : Fin r → ℕ) (hc : c=Polynomial.aeval (rad d z) P)
    (ha : A = Algebra.adjoin K (insert x.val (insert y.val (Set.range fun j => (z j).val))))
    (hx : x.val*u.val=(u.val-2)^2*(1+c.val*(u.val-2)))
    (hy : y.val*u.val=(u.val-2)^4) : Model K A r where
  x := x
  y := y
  c := c
  z := z
  P := P
  d := d
  hc := hc
  gen := by
    intro P k a b g add mul
    rintro ⟨w,hw⟩
    have l : ∀ (t : F) (_ : t ∈ Algebra.adjoin K
        (insert x.val (insert y.val (Set.range fun j => (z j).val)))), ∀ h : t ∈ A, P ⟨t,h⟩ := by
      intro t ht
      induction ht using Algebra.adjoin_induction with
      | mem t ht =>
        intro h
        rcases ht with m|m|⟨j,m⟩
        · rw [show (⟨t,h⟩:A)=x from Subtype.ext m];exact a
        · rw [show (⟨t,h⟩:A)=y from Subtype.ext m];exact b
        · rw [show (⟨t,h⟩:A)=z j from Subtype.ext m.symm];exact g j
      | algebraMap t => exact fun _ => k t
      | add t w v d m n =>
        rw [← ha] at v d
        exact fun _ => add _ _ (m v) (n d)
      | mul t w v d m n =>
        rw [← ha] at v d
        exact fun _ => mul _ _ (m v) (n d)
    exact l w (by rwa [← ha]) hw
  points := by
    intro D _ _ v nv w
    let f := Subalgebra.inclusion le
    obtain ⟨ψ,ev,ez⟩ := chart_lift inc inj sc B hb u hu (fun j => f (z j)) hz v nv w
    have eq : f x*u=(u-2)^2*(1+f c*(u-2)) := by
      apply (show Function.Injective (algebraMap B F) from Subtype.val_injective)
      simp only [map_mul,map_pow,map_one,map_add,map_ofNat,map_sub]
      exact hx
    have ep : f y*u=(u-2)^4 := by
      apply (show Function.Injective (algebraMap B F) from Subtype.val_injective)
      simp only [map_mul,map_pow,map_ofNat,map_sub]
      exact hy
    refine ⟨ψ.comp f,ez,?_,?_⟩
    · simpa only [map_mul,map_pow,map_sub,map_one,map_add,map_ofNat,ev,AlgHom.comp_apply] using congrArg ψ eq
    · simpa only [map_mul,map_pow,map_sub,map_ofNat,ev,AlgHom.comp_apply] using congrArg ψ ep


end Ramified
end

open Ramified InverseChart MvPolynomial

theorem Conjectures.CenterManuscripts.QuarticDiagonalProduct : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (r : ℕ), 0 < r → ∀ (d : Fin r → ℕ), (∀ j, 2 ≤ d j) →
    ∀ P : Polynomial K, 0 < P.natDegree → (∀ n : ℕ, n ≤ 3 → 4*P.eval 0 ≠ n) →
    let inc := algebraMap (MvPolynomial (Option (Fin r)) K)
      (FractionRing (MvPolynomial (Option (Fin r)) K))
    let u := inc (MvPolynomial.X none)
    let z := fun j : Fin r => inc (MvPolynomial.X (some j))
    let t := u-2
    let c := Polynomial.aeval (∑ j, (z j)^(d j)) P
    let x := t^2*(1+c*t)/u
    let y := t^4/u
    let A := Algebra.adjoin K (insert x (insert y (Set.range z)))
    ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C],
      Nonempty (A ≃ₐ[K] TensorProduct K B C) →
        Function.Surjective (algebraMap K B) ∨ Function.Surjective (algebraMap K C)) := by
  classical
  intro K _ _ _ r hr d de P dp good inc u z t c x y A G H' _ _ _ _ dec
  let B := Algebra.adjoin K (insert u (insert u⁻¹ (Set.range z)))
  let R := MvPolynomial (Option (Fin r)) K
  let F := FractionRing R
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have hu : u ≠ 0 := fun h => prime_X.ne_zero (inj (h.trans (map_zero inc).symm))
  have tra : Transcendental K u :=
    (transcendental_algebraMap_iff inj).mpr (MvPolynomial.transcendental_X K none)
  have ht : t ≠ 0 := fun h => tra (by
    rw [show u=2 from sub_eq_zero.mp h]
    simpa only [map_ofNat] using isAlgebraic_algebraMap (R:=K) (A:=F) (2:K))
  have ay : y ≠ 0 := div_ne_zero (pow_ne_zero 4 ht) hu
  have ax : x ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have yz : y ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have zz (j) : z j ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))
  let Z := fun j => (⟨z j,zz j⟩ : A)
  let C' := Polynomial.aeval (rad d Z) P
  have cz : C'.val=c := eval_param A P d Z
  have cc : c ∈ A := cz ▸ C'.property
  have eq : (u-2)^4 = y*u := (div_mul_cancel₀ _ hu).symm
  have eqx : (u-2)^2*(1+c*(u-2)) = x*u := (div_mul_cancel₀ _ hu).symm
  have BU : u ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have BI : u⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have bz (j) : z j ∈ B := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))
  have mapC (k : K) : inc (C k) = algebraMap K F k := (IsScalarTower.algebraMap_apply K R F k).symm
  let V := fun j : Fin r => (X (some j) : R)
  let p := Polynomial.aeval (rad d V) P
  have hp : inc p=c := by
    change (IsScalarTower.toAlgHom K R F) (Polynomial.aeval (rad d V) P)=_
    rw [← Polynomial.aeval_algHom_apply,Model.rad_map]
    rfl
  have en : 4*eval (fun _ => 0) p ≠ 2 := by
    let l := aeval (R:=K) (fun _ : Option (Fin r) => (0:K))
    change 4*l (Polynomial.aeval (rad d V) P) ≠ 2
    rw [← Polynomial.aeval_algHom_apply,Model.rad_map]
    have t (i) : l (V i)=0 := MvPolynomial.aeval_X _ _
    simp only [t,Model.rad_zero de,Model.eval_zero']
    simpa using good 2 (by decide)
  have le : A ≤ B := by
    apply Algebra.adjoin_le
    rintro a (rfl|rfl|⟨j,rfl⟩)
    · have bt : t ∈ B := B.sub_mem BU (by simp)
      let Z' := fun j => (⟨z j,bz j⟩ : B)
      have pc : (Polynomial.aeval (rad d Z') P).val=c := eval_param B P d Z'
      have bc : c ∈ B := pc ▸ (Polynomial.aeval (rad d Z') P).property
      exact B.mul_mem (B.mul_mem (B.pow_mem bt _) (B.add_mem B.one_mem (B.mul_mem bc bt))) BI
    · exact B.mul_mem (B.pow_mem (B.sub_mem BU (by simp)) _) BI
    · exact bz j
  have D : x^3-c^3*y^2-2*c*x*y ≠ 0 := by
    have h := Ramified.test p en inc inj x y (by rw [hp];exact eqx) eq
    rwa [hp] at h
  have v : t+2=u := sub_add_cancel _ _
  have h := recover t c x y (by rw [v];exact eq) (by rw [v];exact eqx) (by rwa [v]) ay
  let H := Subfield.closure (A:Set F)
  have ca : ∀ a ∈ A, a ∈ H := fun _ e => Subfield.subset_closure e
  have cx := ca x ax
  have cy := ca y yz
  have c' := ca c cc
  have two : (2:F) ∈ H := by simp
  have uH : u ∈ H := by
    rw [← v,show t = (c^2*y^2+x*y-2*x^3)/(x^3-c^3*y^2-2*c*x*y) from
      (eq_div_iff D).mpr ((mul_comm _ _).trans h)]
    apply H.add_mem _ two
    apply H.div_mem
    · exact H.sub_mem (H.add_mem (H.mul_mem (pow_mem c' _) (pow_mem cy _)) (H.mul_mem cx cy))
        (H.mul_mem two (pow_mem cx _))
    · exact H.sub_mem (H.sub_mem (pow_mem cx _) (H.mul_mem (pow_mem c' _) (pow_mem cy _)))
        (H.mul_mem (H.mul_mem (H.mul_mem two c') cx) cy)
  have ma (p : R) : inc p ∈ H := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [mapC];exact ca _ (A.algebraMap_mem _)
    | add f g a b => rw [map_add];exact H.add_mem a b
    | mul_X f j a =>
      rw [map_mul]
      apply H.mul_mem a
      cases j with
      | none => exact uH
      | some j => exact ca _ (zz j)
  have fa : IsFractionRing A F := by
    apply fraction
    intro a
    obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective R a
    exact H.div_mem (ma f) (ma g)
  let U : B := ⟨u,BU⟩
  let X' : A := ⟨x,ax⟩
  let Y' : A := ⟨y,yz⟩
  have hx : X'.val*U.val=(U.val-2)^2*(1+C'.val*(U.val-2)) := by rw [cz];exact eqx.symm
  have hy : Y'.val*U.val=(U.val-2)^4 := eq.symm
  let s := realize inc inj mapC le rfl U rfl X' Y' C' Z (fun _ => rfl) P d rfl rfl hx hy
  exact s.indecomposable dec.some hr de dp good u tra (root_integral _ yz eq)
    (inv_integral _ yz hu eq) hx hy
