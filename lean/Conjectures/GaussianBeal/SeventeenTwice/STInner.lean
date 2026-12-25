import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STBase
namespace ST
def J : G := ⟨0,1⟩
lemma normxy (c : G) : c.norm.natAbs = c.re.natAbs ^ 2 + c.im.natAbs ^ 2 := by
  apply Int.ofNat_inj.mp
  rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_def]
  simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_natAbs, sq_abs]
  ring


open NumberField
open NumberField.Units

section UnitClasses
variable {K : Type*} [Field K] [NumberField K]

noncomputable def digitProd (K : Type*) [Field K] [NumberField K]
    (s : Fin (rank K) → Fin 5) : (𝓞 K)ˣ :=
  ∏ i, fundSystem K i ^ (s i).val

lemma classCover (ht : Function.Injective (fun z : torsion K => z^5))
    (x : (𝓞 K)ˣ) : ∃ s y, x = digitProd K s * y^5 := by
  classical
  obtain ⟨⟨z,f⟩,e,_⟩ := exist_unique_eq_mul_prod K x
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective ht z
  change w^5 = z at hw
  let s : Fin (rank K) → Fin 5 := fun i => ⟨(f i % 5).toNat,by omega⟩
  let q := fun i => f i / 5
  refine ⟨s,(w : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ q i,?_⟩
  change x = (z : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ f i at e
  have step (i : Fin (rank K)) : fundSystem K i ^ f i =
      fundSystem K i ^ (s i).val * (fundSystem K i ^ q i)^5 := by
    have eq : f i = ((s i).val : ℤ) + q i * (5:ℤ) := by
      dsimp [s,q]
      omega
    conv => lhs; rw [eq,zpow_add,zpow_mul,zpow_natCast]
    rfl
  rw [e,← hw,Subgroup.coe_pow,mul_pow]
  simp only [step,Finset.prod_mul_distrib,← Finset.prod_pow,digitProd]
  rw [mul_comm _ (∏ i, _), ← mul_assoc, mul_comm (_ * _) (∏ i, _)]

end UnitClasses

structure Cb {R : Type} (e f : R) where
  x : R
  y : R
  z : R
  deriving DecidableEq

namespace Cb
variable {R S : Type} [CommRing R] [CommRing S] {e f : R}
omit [CommRing R] in
lemma eq {p q : Cb e f} (a : p.x=q.x) (b : p.y=q.y) (c : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

instance : Zero (Cb e f) := ⟨⟨0,0,0⟩⟩
instance : One (Cb e f) := ⟨⟨1,0,0⟩⟩
instance : Add (Cb e f) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Neg (Cb e f) := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
instance : Mul (Cb e f) := ⟨fun a b =>
  ⟨a.x*b.x+e*f*(a.y*b.z+a.z*b.y),a.x*b.y+a.y*b.x+e*a.z*b.z,
   a.x*b.z+a.z*b.x+f*a.y*b.y⟩⟩

lemma z0 : (0 : Cb e f) = ⟨0,0,0⟩ := rfl
lemma z1 : (1 : Cb e f) = ⟨1,0,0⟩ := rfl
lemma plus (a b : Cb e f) : a+b = ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩ := rfl
lemma opp (a : Cb e f) : -a = ⟨-a.x,-a.y,-a.z⟩ := rfl
lemma times (a b : Cb e f) : a*b =
    ⟨a.x*b.x+e*f*(a.y*b.z+a.z*b.y),a.x*b.y+a.y*b.x+e*a.z*b.z,
     a.x*b.z+a.z*b.x+f*a.y*b.y⟩ := rfl

set_option maxHeartbeats 1500000 in
instance ringInst : CommRing (Cb e f) := by
  refine { nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := ?_, zero_add := ?_, add_zero := ?_, neg_add_cancel := ?_, add_comm := ?_, left_distrib := ?_, right_distrib := ?_,
           zero_mul := ?_, mul_zero := ?_, mul_assoc := ?_,
           one_mul := ?_, mul_one := ?_, mul_comm := ?_ } <;>
    intros <;> apply Cb.eq <;> simp only [times,plus,opp,z0,z1] <;> ring

def base (e f : R) : R →+* Cb e f where
  toFun x := ⟨x,0,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by simp only [plus,add_zero]
  map_mul' a b := by simp only [times,mul_zero,zero_mul,add_zero]

def lift (e f : R) (φ : R →+* S) : Cb e f →+* Cb (φ e) (φ f) where
  toFun a := ⟨φ a.x,φ a.y,φ a.z⟩
  map_one' := by simp only [z1,map_one,map_zero]
  map_zero' := by simp only [z0,map_zero]
  map_add' a b := by simp only [plus,map_add]
  map_mul' a b := by simp only [times,map_mul,map_add]

def evalAt (φ : R →+* S) (u v : S) (h1 : u*u=φ f*v) (h2 : u*v=φ e*φ f)
    (h3 : v*v=φ e*u) : Cb e f →+* S where
  toFun a := φ a.x + φ a.y * u + φ a.z * v
  map_one' := by simp [z1]
  map_zero' := by simp [z0]
  map_add' a b := by simp only [plus,map_add]; ring
  map_mul' a b := by
    simp only [times,map_mul,map_add]
    linear_combination -(φ a.y*φ b.y)*h1 - (φ a.y*φ b.z+φ a.z*φ b.y)*h2 -
      (φ a.z*φ b.z)*h3

def adj (a : Cb e f) : Cb e f :=
  ⟨a.x^2-e*f*a.y*a.z,e*a.z^2-a.x*a.y,f*a.y^2-a.x*a.z⟩
def nm (a : Cb e f) := a.x^3+e*f*(f*a.y^3+e*a.z^3-3*a.x*a.y*a.z)
lemma adj_id (a : Cb e f) : a*adj a = base e f (nm a) := by
  apply Cb.eq <;> simp only [times,adj,nm,base,RingHom.coe_mk,MonoidHom.coe_mk,
    OneHom.coe_mk] <;> ring

lemma factor (a b c h : R) (hc : c^2=e*f^2*h^3) (he : a^3+b^5=c^17) :
    nm (⟨a,-(c^5*h),0⟩ : Cb e f) = -(b^5) := by
  simp only [nm]
  linear_combination he + c^15*hc
end Cb

namespace Cb
abbrev F := ZMod 5
abbrev M := ZMod 25
def red : M →+* F := ZMod.castHom (by decide : 5 ∣ 25) _
lemma binom {T : Type} [CommRing T] (x y : T) :
    (x+y)^5 = x^5+y^5+5*(x^4*y+2*x^3*y^2+2*x^2*y^3+x*y^4) := by ring

lemma fifthEq {e f : M} (x y : Cb e f)
    (h : lift e f red x = lift e f red y) : x^5=y^5 := by
  have div : ∀ a b : M, red a = red b → ∃ t : M, a = b+5*t := by decide
  obtain ⟨i,hi⟩ := div x.x y.x (congrArg Cb.x h)
  obtain ⟨j,hj⟩ := div x.y y.y (congrArg Cb.y h)
  obtain ⟨k,hk⟩ := div x.z y.z (congrArg Cb.z h)
  let t : Cb e f := ⟨i,j,k⟩
  have b5 : (5 : Cb e f) = base e f 5 := by rw [map_ofNat]
  have H : x = y + 5*t := by
    rw [b5]
    change x = y + (⟨5,0,0⟩ : Cb e f) * t
    apply Cb.eq <;> simp [t,times,plus,hi,hj,hk]
  have z : (25 : Cb e f) = 0 := by
    have hh : (25 : M) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (base e f) hh
  rw [H]
  linear_combination (y^4*t+10*y^3*t^2+50*y^2*t^3+125*y*t^4+125*t^5)*z

lemma cubeU {R : Type} [CommRing R] (e f : R) :
    (⟨0,1,0⟩ : Cb e f)^3 = base e f (e*f^2) := by
  change (⟨0,1,0⟩ : Cb e f)^3 = ⟨e*f^2,0,0⟩
  apply Cb.eq <;> simp only [pow_succ,pow_zero,z1,times] <;> ring
lemma cubeV {R : Type} [CommRing R] (e f : R) :
    (⟨0,0,1⟩ : Cb e f)^3 = base e f (f*e^2) := by
  change (⟨0,0,1⟩ : Cb e f)^3 = ⟨f*e^2,0,0⟩
  apply Cb.eq <;> simp only [pow_succ,pow_zero,z1,times] <;> ring

lemma frob (e f : F) (X : Cb e f) :
    X^25 = if e*f = 0 then base e f X.x else X := by
  have z : (5 : Cb e f) = 0 := by
    have hh : (5 : F) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (base e f) hh
  have add (a b : Cb e f) : (a+b)^25 = a^25 + b^25 := by
    rw [show 25 = 5*5 by decide,pow_mul,pow_mul,pow_mul,binom,z,zero_mul,add_zero,binom,
        z,zero_mul,add_zero]
  have sc (x : F) : (base e f x)^25 = base e f x := by
    rw [← map_pow,show x^25=x from (by decide : ∀ t : F, t^25=t) x]
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  have decomp : X = base e f X.x + base e f X.y * u + base e f X.z * v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have hp (Y : Cb e f) (t : F) (ht : Y^3 = base e f t) :
      Y^25 = base e f (t^8)*Y := by
    rw [show 25 = 3*8+1 by decide, pow_succ,pow_mul,ht,map_pow]
  have h : ∀ p q : F, (p*q^2)^8=if p*q=0 then 0 else 1 := by decide
  conv => lhs; rw [decomp,add,add,mul_pow,mul_pow,sc,sc,sc,hp u _ (cubeU e f),hp v _ (cubeV e f)]
  rw [h e f,h f e,mul_comm f e]
  split <;> simp [← decomp]

lemma unram {e f : M} (h : red e * red f ≠ 0) (Y : Cb e f) :
    (Y^5)^25 = Y^5 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  apply fifthEq
  rw [map_pow,frob,ite_eq_right h]

lemma ram {e f : M} (h : red e * red f = 0) (Y : Cb e f) :
    (Y^5)^25 = base e f (Y.x^5) := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,map_pow]
  apply fifthEq
  rw [map_pow,frob,ite_eq_left h]
  change (⟨red Y.x,0,0⟩ : Cb (red e) (red f)) = ⟨red Y.x,red 0,red 0⟩
  rw [map_zero]

lemma localTest {e f : M} (A V Y : Cb e f) (eqn : A = V*Y^5)
    (h : red e * red f ≠ 0) : A^25*V = V^25*A := by
  rw [eqn,mul_pow,unram h]
  ring
end Cb

namespace Cb
lemma prime3 : Prime (3 : G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

def multiple (n : ℤ) (x : G) := n ∣ x.re ∧ n ∣ x.im
lemma mult (n : ℤ) (x : G) : (n : G) ∣ x ↔ multiple n x := by
  constructor
  · rintro ⟨⟨r,s⟩,rfl⟩
    rw [Zsqrtd.smul_val]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨⟨r,s⟩,by rw [Zsqrtd.smul_val]; exact Zsqrtd.ext hr hs⟩

lemma mod3 (a b c r : G) (he : a^3+b^5=c^17) (hb : 3 ∣ b)
    (hr : multiple 3 (c^17-r^3)) : ∃ t, a=r+3*t := by
  have q : (3:G) ∣ c^17-r^3 := by simpa using (mult _ _).mpr hr
  rw [← he,add_sub_right_comm] at q
  have qb := dvd_pow hb (by decide : (5:ℕ) ≠ 0)
  have h0 := (dvd_add_left qb).mp q
  have H : (3:G) ∣ (a-r)^3 := by
    rw [show (a-r)^3=a^3-r^3+3*(a*r^2-a^2*r) by ring]
    exact dvd_add h0 (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := prime3.dvd_of_dvd_pow H
  exact ⟨t,by rw [← ht]; ring⟩

lemma skip3 (a b c r : G) (he : a^3+b^5=c^17)
    (hr : multiple 3 (c^17-r^3)) (h : ¬multiple 9 (c^17-r^3)) : IsCoprime b 3 := by
  apply IsCoprime.symm
  apply prime3.coprime_iff_not_dvd.mpr
  intro hb
  obtain ⟨t,rfl⟩ := mod3 _ _ _ _ he hb hr
  obtain ⟨z,rfl⟩ := hb
  apply h
  apply (mult _ _).mp
  rw [← he]
  norm_num
  exact ⟨r^2*t+3*r*t^2+3*t^3+27*z^5,by ring⟩

variable {e f : G} {K : Type} [Field K] [NumberField K]

end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]

lemma adjProd (A B : Cb e f) : adj (A*B)=adj A * adj B := by
  apply Cb.eq <;> simp only [adj,times] <;> ring

def quad (x : Cb e f) := x.x^2-e*f*x.y*x.z

lemma adjQuad (A : Cb e f) :
    adj A = A^2 - base e f (3*A.x)*A + base e f (3*quad A) := by
  have q (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [adj,quad,q,sub_eq_add_neg,opp,plus,times,sq] <;> ring

end Cb


namespace Cb
open Ideal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev fifthMap (K : Type) [Field K] [NumberField K] :=
  (powMonoidHom 5 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K))
abbrev Kernel5 (K : Type) [Field K] [NumberField K] := ↥(fifthMap K).ker
abbrev Full (K : Type) [Field K] [NumberField K] :=
  Additive (ClassGroup (𝓞 K) ⧸ (fifthMap K).range)
def width (f : G) : ℕ :=
  if f = ⟨49,19⟩ ∨ f = ⟨55,3⟩ ∨ f = ⟨75,7⟩ ∨ f = ⟨65,53⟩ then 5 else 1

lemma cardFive : Nat.card (Kernel5 K) = Nat.card (Full K) := by
  let F := fifthMap K
  have hi : F.ker.index = Nat.card F.range := by
    rw [Subgroup.index_eq_card];exact Nat.card_congr (QuotientGroup.quotientKerEquivRange F).toEquiv
  have hr : Nat.card (Full K) = F.range.index :=
    (Nat.card_congr Additive.ofMul.symm).trans F.range.index_eq_card.symm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=↥F.range))
  rw [hr,← hi,F.ker.index_mul_card,hi,F.range.card_mul_index]

def rawCl (I : Ideal (𝓞 K)) : Full K := by
  classical
  exact if h : I ∈ (Ideal (𝓞 K))⁰ then
    Additive.ofMul (QuotientGroup.mk (ClassGroup.mk0 ⟨I,h⟩)) else 0

lemma fullFive (x : Full K) : (5:ℕ) • x = 0 := by
  obtain ⟨x,rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk x : ClassGroup (𝓞 K) ⧸ (fifthMap K).range)^5=1
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact ⟨x,rfl⟩

lemma fullOne (x : 𝓞 K) : rawCl (span {x}) = 0 := by
  classical
  unfold rawCl
  split
  next h => rw [(ClassGroup.mk0_eq_one_iff h).mpr ⟨x,rfl⟩];rfl
  next => rfl

class Cut (K : Type) [Field K] [NumberField K] where
  carrier : Type
  group : AddCommGroup carrier
  proj : let _ := group; Full K →+ carrier
  onto : Function.Surjective proj

abbrev H (K : Type) [Field K] [NumberField K] [Cut K] := Cut.carrier (K:=K)
variable [Cut K]
instance hgroup : AddCommGroup (H K) := Cut.group (K:=K)
def cl (I : Ideal (𝓞 K)) : H K := Cut.proj (K:=K) (rawCl I)
lemma cl_mul {I J : Ideal (𝓞 K)} (h : I*J ≠ 0) : cl (I*J) = cl I + cl J := by
  classical
  have i := mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul h)
  have j := mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul h)
  unfold cl rawCl
  rw [dite_eq_left (mem_nonZeroDivisors_of_ne_zero h),dite_eq_left i,dite_eq_left j]
  rw [show (⟨I*J,_⟩ : (Ideal (𝓞 K))⁰) = ⟨I,i⟩ * ⟨J,j⟩ from rfl,map_mul,← map_add]
  rfl
lemma cl_one (x : 𝓞 K) : cl (span {x}) = 0 := by
  rw [cl,fullOne,map_zero]
lemma five (x : H K) : (5:ℕ) • x = 0 := by
  obtain ⟨y,rfl⟩ := Cut.onto (K:=K) x
  rw [← map_nsmul,fullFive,map_zero]
lemma clzero : cl (0 : Ideal (𝓞 K))=0 := by
  classical
  have hn : (0 : Ideal (𝓞 K)) ∉ (Ideal (𝓞 K))⁰ := fun h => mem_nonZeroDivisors_iff_ne_zero.mp h rfl
  rw [cl,rawCl,dite_eq_right hn,map_zero]
end
end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
structure Setup (φ : Cb e f →+* 𝓞 K) : Prop where
  inj : Function.Injective φ
  index3 : ∀ x, ∃ X, φ X = 3*x
  rank2 : rank K = 2
  tors : Function.Injective (fun z : torsion K => z^5)
  class5 : Nat.card (Kernel5 K) ≤ width f

end Cb

namespace Cb

def FieldOK (e f : G) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : Cb e f →+* 𝓞 K), Setup φ

end Cb
namespace Cb
noncomputable section
variable {R : Type} [CommRing R] {e f : R}

abbrev alg (e f : R) : Algebra R (Cb e f) := (base e f).toAlgebra
local instance : Algebra R (Cb e f) := alg e f

def coord (e f : R) : Cb e f ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.x,X.y,X.z]
  invFun v := ⟨v 0,v 1,v 2⟩
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by
    let t := (⟨r,0,0⟩:Cb e f)*x
    change ![t.x,t.y,t.z] = r • ![x.x,x.y,x.z]
    funext i
    fin_cases i <;> simp [t,times]

def basis (e f : R) := Module.Basis.ofEquivFun (coord e f)

lemma mat (X : Cb e f) : Algebra.leftMulMatrix (basis e f) X =
    !![X.x,e*f*X.z,e*f*X.y; X.y,X.x,e*X.z; X.z,f*X.y,X.x] := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply]
  unfold basis
  rw [Module.Basis.ofEquivFun_repr_apply]
  have h (i : Fin 3) : Module.Basis.ofEquivFun (coord e f) i =
      (coord e f).symm (Pi.single i 1) := by
    apply (coord e f).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  have c (x : Cb e f) : coord e f x = ![x.x,x.y,x.z] := rfl
  have d (w : Fin 3 → R) : (coord e f).symm w = ⟨w 0,w 1,w 2⟩ := rfl
  rw [h,c,d]
  fin_cases i <;> fin_cases j <;> simp [times]

lemma traceCb (X : Cb e f) : Algebra.trace R _ X = 3*X.x := by
  rw [Algebra.trace_eq_matrix_trace (basis e f),mat,Matrix.trace_fin_three]
  simp
  ring

lemma normCb (X : Cb e f) : Algebra.norm R X = nm X := by
  rw [Algebra.norm_eq_matrix_det (basis e f),mat,Matrix.det_fin_three]
  simp [nm]
  ring

lemma adjAdj (X : Cb e f) : adj (adj X) = base e f (nm X) * X := by
  change _ = (⟨nm X,0,0⟩ : Cb e f)*X
  apply Cb.eq <;> simp only [adj,nm,times] <;> ring

lemma fieldOf {k : Type} [Field k] {p q : k} (nc : ∀ r : k, r^3 ≠ p*q^2) :
    IsField (Cb p q) := by
  have hn : p*q^2 ≠ 0 := by intro H; exact nc 0 (by rw [H]; ring)
  have hz (X : Cb p q) (h : adj X=0) : X=0 := by
    have h1 := congrArg Cb.x h
    have h2 := congrArg Cb.y h
    have h3 := congrArg Cb.z h
    simp only [adj,z0,sub_eq_zero] at h1 h2 h3
    have hy : X.y=0 := by
      by_contra hy
      apply nc (X.x / X.y)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
      linear_combination X.x*h1 - p*q*X.y*h3
    rw [hy,mul_zero,zero_mul] at h1
    have hx := eq_zero_of_pow_eq_zero h1
    rw [hx,zero_mul] at h2
    have hw := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left (left_ne_zero_of_mul hn))
    exact Cb.eq hx hy hw
  refine ⟨⟨0,1,fun h => zero_ne_one (congrArg Cb.x h : (0:k)=1)⟩, mul_comm,?_⟩
  intro X hX
  have H : nm X ≠ 0 := by
    intro hx
    exact hX (hz _ (hz _ (by rw [adjAdj,hx,map_zero,zero_mul])))
  exact ⟨adj X * base p q (nm X)⁻¹,by rw [← mul_assoc,adj_id,← map_mul,mul_inv_cancel₀ H,map_one]⟩

abbrev L := FractionRing G
def inc := algebraMap G L

lemma noncube {e f : G} (hs : Squarefree (e*f)) (h : (e*f^2).norm.natAbs < (e*f).norm.natAbs^3) : ∀ r : L, r^3 ≠ inc e*(inc f)^2 := by
  intro r hr
  have hi : IsIntegral G r := by
    apply IsIntegral.of_pow (by decide : 0 < 3)
    rw [hr,← map_pow,← map_mul]
    exact isIntegral_algebraMap
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have h1 : x^3=e*f^2 := by
    apply IsFractionRing.injective G L
    rw [map_pow,map_mul,map_pow]
    exact hr
  have hx : (x^3).norm=x.norm^3 := map_pow Zsqrtd.normMonoidHom _ _
  rw [← h1,hx,Int.natAbs_pow] at h
  have hd : e*f ∣ x := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (by rw [h1,sq,← mul_assoc];exact dvd_mul_right _ _)
  obtain ⟨q,hq⟩ := hd
  have hn : q ≠ 0 := by intro hz;rw [hq,hz,mul_zero] at h1;exact (mul_ne_zero (left_ne_zero_of_mul hs.ne_zero) (pow_ne_zero 2 (right_ne_zero_of_mul hs.ne_zero))) (by simpa using h1.symm)
  exact h.not_ge (Nat.pow_le_pow_left (by rw [hq];exact GaussianInt.norm_le_norm_mul_left _ hn) _)

lemma clear {e f : G} (he : Squarefree e) (hf : Squarefree f) (hc : IsCoprime e f)
    (x y z n : G) (h : nm (⟨e*f*x,y,z⟩:Cb e f) = (e*f)^3*n) :
    e*f ∣ y ∧ e*f ∣ z := by
  have hp := mul_ne_zero he.ne_zero hf.ne_zero
  simp only [nm] at h
  have eq : f*y^3+e*z^3=e*f*(e*f*(n-x^3)+3*x*y*z) := by
    apply mul_left_cancel₀ hp
    linear_combination h
  have h1 : e ∣ f*y^3+e*z^3 := by rw [eq,mul_assoc]; exact dvd_mul_right _ _
  have h2 : f ∣ f*y^3+e*z^3 := by rw [eq,mul_comm e f,mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨u,rfl⟩ := (he.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right e _)).mp h1))
  obtain ⟨v,rfl⟩ := (hf.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.symm.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_right f _)).mp h2))
  have E : e^2*u^3+f^2*v^3=e*f*(n-x^3+3*x*u*v) := by
    apply mul_left_cancel₀ hp
    linear_combination eq
  have h3 : f ∣ e^2*u^3+f^2*v^3 := by rw [E,mul_comm e f,mul_assoc]; exact dvd_mul_right _ _
  have h4 : e ∣ e^2*u^3+f^2*v^3 := by rw [E,mul_assoc]; exact dvd_mul_right _ _
  have H := (hf.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.symm.pow_right.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self f (by decide : 2 ≠ 0)) _)).mp h3))
  have I := (he.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.pow_right.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self e (by decide : 2 ≠ 0)) _)).mp h4))
  exact ⟨mul_dvd_mul_left _ H,by rw [mul_comm e f]; exact mul_dvd_mul_left _ I⟩

def gcoord : G ≃ₗ[ℤ] ℤ × ℤ := AddEquiv.toIntLinearEquiv
  { toFun := fun x : G => (x.re,x.im)
    invFun := fun p => ⟨p.1,p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

local instance : CharZero L := IsFractionRing.charZero G
lemma dimL : Module.finrank ℚ L = 2 := by
  let _ : Algebra ℤ L := Ring.toIntAlgebra L
  let _ : IsScalarTower ℤ ℚ L := by constructor; intro x y z; simp [Algebra.smul_def,mul_assoc]
  rw [IsFractionRing.finrank_eq ℤ ℚ G L, gcoord.finrank_eq]
  simp

variable {a b : G}
abbrev Ext (a b : G) := Cb (inc a) (inc b)
abbrev emb (a b : G) := lift a b inc

lemma embInt (x : Cb a b) : IsIntegral ℤ (emb a b x) := by
  let _ : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
  let _ : Module.Finite G (Cb a b) := Module.Finite.equiv (coord a b).symm
  let _ : Module.Finite ℤ (Cb a b) := Module.Finite.trans G (Cb a b)
  exact (IsIntegral.of_finite ℤ x).map_of_comp_eq (RingHom.id ℤ) (emb a b) (Subsingleton.elim _ _)

lemma embInj (a b : G) : Function.Injective (emb a b) := by
  intro x y h
  apply Cb.eq
  · exact IsFractionRing.injective G L (congrArg Cb.x h)
  · exact IsFractionRing.injective G L (congrArg Cb.y h)
  · exact IsFractionRing.injective G L (congrArg Cb.z h)

lemma pull (x : Ext a b) (ha : Squarefree a) (hb : Squarefree b)
    (hc : IsCoprime a b) (hn : IsIntegral G (nm x))
    (hx : IsIntegral G (3*x.x)) (hy : IsIntegral G (3*(inc a*inc b*x.y)))
    (hz : IsIntegral G (3*(inc a*inc b*x.z))) :
    ∃ X, emb a b X = 3*x := by
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hn
  change inc u=_ at hu
  change inc v=_ at hv
  change inc w=_ at hw
  change inc n=_ at hn
  have emb0 : Function.Injective inc := IsFractionRing.injective G L
  have h : nm (⟨a*b*u,v,w⟩ : Cb a b)=(a*b)^3*(27*n) := by
    apply emb0
    simp only [nm,map_mul,map_add,map_sub,map_pow,map_ofNat,hu,hv,hw,hn]
    ring
  obtain ⟨⟨z,h1⟩,⟨t,h2⟩⟩ := clear ha hb hc _ _ _ _ h
  have hne : inc a * inc b ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff inc emb0).mpr (mul_ne_zero ha.ne_zero hb.ne_zero)
  rw [h1,map_mul,map_mul] at hv
  rw [h2,map_mul,map_mul] at hw
  have hv' : inc z=3*x.y := mul_left_cancel₀ hne (by rw [hv];ring)
  have hw' : inc t=3*x.z := mul_left_cancel₀ hne (by rw [hw];ring)
  refine ⟨⟨u,z,t⟩,?_⟩
  rw [← map_ofNat (base (inc a) (inc b)) 3]
  change (⟨inc u,inc z,inc t⟩ : Ext a b) = ⟨3,0,0⟩ * x
  apply Cb.eq <;> simp [times,hu,hv',hw']

section
variable {K : Type} [Field K] [NumberField K]

lemma noFifth (dim : Module.finrank ℚ K = 6) (u : (𝓞 K)ˣ) (hu : u^5=1) : u=1 := by
  by_contra ht
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := IsPrimitiveRoot.coe_coe_iff.mpr
    (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hu ht))
  let z : K := algebraMap (𝓞 K) K u
  let S := IntermediateField.adjoin ℚ ({z} : Set K)
  have d : Module.finrank ℚ S = 4 := by
    unfold S
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ z),
      ← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide)),
      Polynomial.natDegree_cyclotomic,Nat.totient_prime (by decide)]
  have hm := Module.finrank_mul_finrank ℚ S K
  rw [dim,d] at hm
  omega

lemma rnk (dim : Module.finrank ℚ K = 6) (ψ : G →+* K) (hi : Function.Injective ψ) :
    rank K = 2 := by
  have hJ : IsPrimitiveRoot J 4 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro n hn ht; interval_cases n <;> decide⟩
  have h := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (hJ.map_of_injective hi)
  have r := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [dim,h] at r
  rw [rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,h]
  omega
end

def Required (a b : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb a b →+* 𝓞 K),
    Module.finrank ℚ K = 6 → Function.Injective φ → (∀ x, ∃ y, φ y=3*x) →
    Nat.card (Kernel5 K) ≤ width b

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma construct (h : (a*b^2).norm.natAbs < (a*b).norm.natAbs^3)
    (ha : Squarefree a) (hb : Squarefree b) (hc : IsCoprime a b)
    (need : Required a b) : FieldOK a b := by
  let _ : Field (Ext a b) := (fieldOf (noncube (squarefree_mul_iff.mpr ⟨hc.isRelPrime,ha,hb⟩) h)).toField
  let _ : CharZero (Ext a b) := ⟨by
    intro x y he
    have ht : (base (inc a) (inc b)) (x:L) = base _ _ (y:L) := by rw [map_natCast,map_natCast,he]
    exact Nat.cast_injective (R:=L) (congrArg Cb.x ht)⟩
  let _ : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by rw [dimL];decide)
  let _ : FiniteDimensional L (Ext a b) := Module.Finite.equiv (coord (inc a) (inc b)).symm
  let _ : NumberField L := ⟨⟩
  let _ : NumberField (Ext a b) := NumberField.of_module_finite L _
  have dim : Module.finrank ℚ (Ext a b) = 6 := by
    rw [← Module.finrank_mul_finrank ℚ L,dimL,Module.finrank_eq_card_basis (basis (inc a) (inc b))]
    rfl
  let φ : Cb a b →+* 𝓞 (Ext a b) :=
    (emb a b).codRestrict (integralClosure ℤ (Ext a b)) embInt
  have inj : Function.Injective φ := fun x y hxy => embInj _ _ (congrArg Subtype.val hxy)
  have index3 : ∀ x, ∃ y, φ y=3*x := by
    let _ : Algebra G (Ext a b) := ((base (inc a) (inc b)).comp inc).toAlgebra
    let _ : IsScalarTower G L (Ext a b) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    intro X
    let x : Ext a b := X.val
    have hx : IsIntegral ℤ x := X.property
    have hh : IsIntegral G x := hx.tower_top
    have hh' (z : Ext a b) (hz : IsIntegral ℤ z) : IsIntegral G (3*z.x) := by
      rw [← traceCb]
      exact Algebra.isIntegral_trace (L:=L) (R:=G) hz.tower_top
    have hN : IsIntegral G (nm x) := by
      rw [← normCb]
      exact Algebra.isIntegral_norm L hh
    have HY := hh' _ (hx.mul (embInt (a:=a) (b:=b) ⟨0,0,1⟩))
    have HZ := hh' _ (hx.mul (embInt (a:=a) (b:=b) ⟨0,1,0⟩))
    change IsIntegral G (3*(x*(⟨inc 0,inc 0,inc 1⟩ : Ext a b)).x) at HY
    change IsIntegral G (3*(x*(⟨inc 0,inc 1,inc 0⟩ : Ext a b)).x) at HZ
    simp only [map_zero,map_one,times,mul_zero,mul_one,zero_add,add_zero] at HY HZ
    obtain ⟨Y,hY⟩ := pull x ha hb hc hN (hh' x hx) HY HZ
    refine ⟨Y,Subtype.ext ?_⟩
    change emb a b Y = algebraMap (𝓞 (Ext a b)) (Ext a b) (3*X)
    rw [map_mul,map_ofNat]
    exact hY
  let ψ := (emb a b).comp (base a b)
  have ih : Function.Injective ψ := (embInj a b).comp (fun x y hxy => congrArg Cb.x hxy)
  refine ⟨Ext a b,_,_,φ,inj,index3,rnk dim ψ ih,?_,need _ φ dim inj index3⟩
  intro x y he
  apply Subtype.ext
  apply div_eq_one.mp
  apply noFifth dim
  have eq : (x : (𝓞 (Ext a b))ˣ)^5 = y.val^5 := congrArg Subtype.val he
  rw [div_pow,eq,div_self']

lemma sfPrime {x : G} (hx : x.norm.natAbs.Prime) : Squarefree x := by
  apply Irreducible.squarefree
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))

lemma sfTwo {x : G} (y z : G) (he : x=y*z) (hc : IsCoprime y z)
    (hy : y.norm.natAbs.Prime) (hz : Squarefree z) : Squarefree x :=
  he.symm ▸ squarefree_mul_iff.mpr ⟨hc.isRelPrime,sfPrime hy,hz⟩

lemma sfSeven : Squarefree (⟨7,0⟩ : G) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7).mpr (by decide)).squarefree

end
end Cb
namespace Cb
noncomputable section
open Module Matrix

variable {e f : G} {K : Type} [Field K] [NumberField K]
local instance : Algebra G (Cb e f) := alg e f
local instance : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
local instance : Module.Free ℤ G := Module.Free.of_equiv gcoord.symm
local instance : Module.Finite G (Cb e f) := Module.Finite.equiv (coord e f).symm
local instance : Module.Free G (Cb e f) := Module.Free.of_equiv (coord e f).symm
local instance : Module.Finite ℤ (Cb e f) := Module.Finite.trans G _
local instance : Module.Free ℤ (Cb e f) := Module.Free.trans (R:=ℤ) (S:=G) (M:=Cb e f)

def gp : G ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re,z.im]
  invFun v := ⟨v 0,v 1⟩
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' r z := by
    funext i
    fin_cases i <;> simp

lemma gmat (x : G) : Algebra.leftMulMatrix (Basis.ofEquivFun gp) x =
    !![x.re,-x.im;x.im,x.re] := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply,Basis.ofEquivFun_repr_apply]
  have h (i : Fin 2) : Basis.ofEquivFun gp i = gp.symm (Pi.single i 1) := by
    apply gp.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Basis.ofEquivFun_repr_apply,Basis.repr_self]
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  have c (x : G) : gp x = ![x.re,x.im] := rfl
  have d (w : Fin 2 → ℤ) : gp.symm w = ⟨w 0,w 1⟩ := rfl
  rw [h,c,d]
  fin_cases i <;> fin_cases j <;> simp

lemma gtrace (z : G) : Algebra.trace ℤ G z = 2*z.re := by
  rw [Algebra.trace_eq_matrix_trace (Basis.ofEquivFun gp),gmat,Matrix.trace_fin_two]
  simp [two_mul]

lemma gnorm (z : G) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (Basis.ofEquivFun gp),gmat,Matrix.det_fin_two]
  simp [Zsqrtd.norm_def]

lemma ctr (z : Cb e f) : Algebra.trace ℤ _ z = 6*z.x.re := by
  rw [← Algebra.trace_trace (S:=G),traceCb,gtrace,show (3:G) = ⟨3,0⟩ by decide]
  simp
  ring

lemma cnm (z : Cb e f) : Algebra.norm ℤ z = (nm z).norm := by
  rw [← Algebra.norm_norm (S:=G),normCb,gnorm]

lemma transfer (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (X : Cb e f) :
    Algebra.trace ℤ _ (φ X) = 6*X.x.re ∧ Algebra.norm ℤ (φ X) = (nm X).norm := by
  choose t ht using hs
  let T : 𝓞 K →ₗ[ℤ] Cb e f := AddMonoidHom.toIntLinearMap
    { toFun := t
      map_zero' := hi (by rw [ht,mul_zero,map_zero])
      map_add' := fun x y => hi (by rw [ht,map_add,ht,ht,mul_add]) }
  let P := φ.toIntAlgHom.toLinearMap
  let F := Algebra.lmul ℤ (Cb e f) X
  let H := Algebra.lmul ℤ (𝓞 K) (φ X)
  have eq1 : T.comp (P.comp F) = (3:ℤ) • F := by
    apply LinearMap.ext; intro x
    apply hi
    change φ (t (φ (X*x))) = φ ((3:ℤ) • (X*x))
    rw [ht,zsmul_eq_mul,map_mul φ (↑(3:ℤ)),map_intCast];norm_num
  have eq2 : (P.comp F).comp T = (3:ℤ) • H := by
    apply LinearMap.ext; intro x
    change φ (X*t x) = (3:ℤ) • (φ X*x)
    rw [map_mul,ht,zsmul_eq_mul];norm_num;ring
  rw [← ctr,← cnm,Algebra.trace_apply,Algebra.trace_apply,Algebra.norm_apply,Algebra.norm_apply]
  constructor
  · have v := LinearMap.trace_comp_comm' (P.comp F) T
    rw [eq1,eq2,map_smul,map_smul] at v
    change LinearMap.trace ℤ _ H = LinearMap.trace ℤ _ F
    simpa using v.symm
  · have r : finrank ℤ (Cb e f)=6 := by
      rw [← Module.finrank_mul_finrank ℤ G,gcoord.finrank_eq,Module.finrank_prod,
        Module.finrank_eq_card_basis (basis e f)]
      simp
    have s := (RingOfIntegers.rank K).trans hd
    let v := finBasisOfFinrankEq ℤ _ r
    let w := finBasisOfFinrankEq ℤ _ s
    have h := Matrix.det_mul_comm (LinearMap.toMatrix v w (P.comp F)) (LinearMap.toMatrix w v T)
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,LinearMap.det_toMatrix,
      LinearMap.det_toMatrix,eq1,eq2,LinearMap.det_smul,LinearMap.det_smul,r,s] at h
    exact mul_left_cancel₀ (by norm_num : (3:ℤ)^6 ≠ 0) h
abbrev Six := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)
def gen (e f : G) : Six → Cb e f :=
  Sum.elim ![1,⟨J,0,0⟩] (Sum.elim ![⟨0,1,0⟩,⟨0,J,0⟩] ![⟨0,0,1⟩,⟨0,0,J⟩])
def block (z : G) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![6*z.re,-6*z.im; -6*z.im,-6*z.re]
def gram (z : G) : Matrix Six Six ℤ :=
  fromBlocks (block 1) 0 0 (fromBlocks 0 (block z) (block z) 0)

lemma gram_det (z : G) : (gram z).det.natAbs = (216*z.norm.natAbs)^2 := by
  let B := block z
  let M := fromBlocks 0 B B 0
  have hs : M.det^2=(B.det^2)^2 := by
    rw [sq,← det_mul]
    unfold M
    rw [fromBlocks_multiply]
    simp only [zero_mul,mul_zero,zero_add,add_zero,det_fromBlocks_zero₂₁,det_mul]
    ring
  have h : M.det.natAbs = B.det.natAbs^2 := by
    have ht := congrArg Int.natAbs hs
    rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow] at ht
    exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp ht
  have hb (a : G) : (block a).det = -36 * a.norm := by
    rw [block,det_fin_two,Zsqrtd.norm_def]
    simp
    ring
  rw [gram,det_fromBlocks_zero₂₁,Int.natAbs_mul,h]
  unfold B
  rw [hb,hb,Int.natAbs_mul,Int.natAbs_mul,Zsqrtd.norm_one]
  norm_num
  ring

set_option maxHeartbeats 2500000 in
lemma disc_bound (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0) :
    (discr K).natAbs ≤ (216*(e*f).norm.natAbs)^2 := by
  let v : Six → 𝓞 K := φ ∘ gen e f
  have H : Algebra.traceMatrix ℤ v = gram (e*f) := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    unfold v
    simp only [Function.comp_apply,← map_mul,(transfer φ hi hs hd _).1]
    rcases i with i|i|i <;> rcases j with j|j|j <;> fin_cases i <;> fin_cases j <;>
      simp [gen,gram,block,z1,times,J] <;> ring
  let b := (finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hd)).reindex
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Six=6)).symm
  have hh := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,Algebra.discr_def,H] at hh
  have dv : (discr K).natAbs ∣ (216*(e*f).norm.natAbs)^2 := by
    rw [← gram_det,Int.natAbs_dvd_natAbs,hh]
    exact dvd_mul_left _ _
  have hp : 0 < (e*f).norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hn)
  exact Nat.le_of_dvd (by positivity) dv

end
end Cb
namespace Cb
open NumberField Module
open scoped nonZeroDivisors

variable {e f : G} {K : Type} [Field K] [NumberField K]
lemma smallClass (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 7*(e*f).norm.natAbs := by
  obtain ⟨I,hi',h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I,hi',?_⟩
  have hJ : IsPrimitiveRoot J 4 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro n hn ht; interval_cases n <;> decide⟩
  let ψ := (algebraMap (𝓞 K) K).comp (φ.comp (base e f))
  have hiψ : Function.Injective ψ := (IsFractionRing.injective _ _).comp
    (hi.comp (fun x y hxy => congrArg Cb.x hxy))
  have hr := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (hJ.map_of_injective hiψ)
  have hdim := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hr,hd] at hdim
  rw [hd,show InfinitePlace.nrComplexPlaces K = 3 by omega] at h
  let d := (e*f).norm.natAbs
  have hD : Real.sqrt |(discr K:ℝ)| ≤ 216*d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← Int.cast_abs]
    have hh := disc_bound φ hi hs hd hn
    have hh' : |discr K| ≤ (216*(d:ℤ))^2 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact_mod_cast hh'
  have hp : (4/Real.pi)^3 ≤ (4/3.14 : ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by gcongr; exact Real.pi_gt_d2.le) _
  have bound : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 7*d := by
    refine h.trans ((mul_le_mul hp (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity) (by positivity)).trans ?_)
    norm_num [Nat.factorial]
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  exact_mod_cast bound

end Cb
namespace Cb
open Ideal
open scoped nonZeroDivisors
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]
def Short (e f : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
    Module.finrank ℚ K = 6 → Function.Injective φ → (∀ x, ∃ y, φ y=3*x) →
    ∃ X : Ideal (𝓞 K), (width f = 1 → rawCl X = 0) ∧
      ∀ [Cut K], cl X = 0 → ∀ P : Ideal (𝓞 K), Prime P →
        Ideal.absNorm P ≤ 7*(e*f).norm.natAbs → cl P = 0

lemma fullSmall (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (h : Short e f) : Nat.card (Kernel5 K) ≤ width f := by
  classical
  obtain ⟨X,hX,HX⟩ := h K φ hd hi hs
  let U := AddSubgroup.zmultiples (rawCl X)
  let _ : Cut K := ⟨Full K ⧸ U,inferInstance,QuotientAddGroup.mk' U,QuotientAddGroup.mk'_surjective U⟩
  have hx : cl X = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩)
  let N := 7*(e*f).norm.natAbs
  have aux (I : Ideal (𝓞 K)) : Ideal.absNorm I ≤ N → cl I=0 := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => clzero
    | h₂ I hu =>
      rw [Ideal.isUnit_iff] at hu
      subst I
      intro _
      simpa using cl_one (K:=K) 1
    | h₃ I P hI hP ih =>
      intro hN
      have i := mem_nonZeroDivisors_of_ne_zero hI
      have p := mem_nonZeroDivisors_of_ne_zero hP.ne_zero
      rw [map_mul] at hN
      have hp := HX hx P hP (le_trans (Nat.le_mul_of_pos_right _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨I,i⟩)) hN)
      have hq := ih (le_trans (Nat.le_mul_of_pos_left _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨P,p⟩)) hN)
      rw [cl_mul (mul_ne_zero hP.ne_zero hI),hp,hq,zero_add]
  have gen (y : Full K) : ∃ z : ℤ, z • rawCl X = y := by
    obtain ⟨y,rfl⟩ := Additive.ofMul.surjective y
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨I,rfl,hI⟩ := smallClass φ hi hs hd hn y
    have hc := aux I hI
    unfold cl at hc
    rw [rawCl,dite_eq_left I.property] at hc
    exact AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hc)
  let g : Fin (width f) → Full K := fun i => (i.val:ℤ) • rawCl X
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨z,rfl⟩ := gen y
    have hm : width f = 1 ∨ width f = 5 := by unfold width;split <;> simp
    rcases hm with h1|h5
    · exact ⟨⟨0,by omega⟩,by simp [g,hX h1]⟩
    · refine ⟨⟨(z % 5).toNat,by omega⟩,?_⟩
      have he : (5:ℤ) • rawCl X=0 := by exact_mod_cast fullFive (rawCl X)
      change ((z % 5).toNat:ℤ) • rawCl X=z • rawCl X
      rw [show ((z % 5).toNat:ℤ)=z-(z/5)*5 by omega,sub_smul,mul_smul,he,smul_zero,sub_zero]
  rw [cardFive]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective g sur

lemma lower (h : Short e f) (hne : e*f ≠ 0) : Required e f :=
  fun _ _ _ φ hd hi hs => fullSmall φ hi hs hd hne h
end
end Cb
namespace Cb
open Ideal
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]

def pairI {R : Type} [CommRing R] (a b : R) : Ideal R := span {a} ⊔ span {b}
lemma firstI {R : Type} [CommRing R] (a b : R) : a ∈ pairI a b :=
  Ideal.mem_sup_left (mem_span_singleton_self a)
lemma secondI {R : Type} [CommRing R] (a b : R) : b ∈ pairI a b :=
  Ideal.mem_sup_right (mem_span_singleton_self b)

omit [NumberField K] in
lemma pairProd (a b c : 𝓞 K) (h : IsCoprime a b) :
    pairI (a*b) c = pairI a c * pairI b c := by
  have e : IsCoprime (pairI a c) (pairI b c) := by
    rw [isCoprime_iff_sup_eq]
    have h' := (isCoprime_span_singleton_iff _ _).mpr h
    exact top_unique ((isCoprime_iff_sup_eq.mp h').symm.le.trans (sup_le_sup le_sup_left le_sup_left))
  unfold pairI at *
  apply le_antisymm
  · apply sup_le
    · rw [← span_singleton_mul_span_singleton]
      exact Ideal.mul_mono le_sup_left le_sup_left
    · rw [mul_eq_inf_of_isCoprime e]
      exact le_inf le_sup_right le_sup_right
  · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,span_singleton_mul_span_singleton]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

omit [NumberField K] in
lemma baseInj (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) :
    Function.Injective (φ.comp (base e f)) := hi.comp fun _ _ h => congrArg Cb.x h

abbrev Lab := G × G
def delta (e f r : G) : Cb e f := ⟨-r,1,0⟩
def col (φ : Cb e f →+* 𝓞 K) (t : Lab) :=
  pairI (φ (base e f t.1)) (φ (delta e f t.2))

lemma evalId (w : Cb e f) (r : G) :
    base e f f*w = base e f (f*(w.x+w.y*r)+w.z*r^2) +
      delta e f r * ⟨f*w.y+w.z*r,w.z,0⟩ := by
  have h (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [h,delta,times,plus] <;> ring

omit [NumberField K] in
lemma pairOne (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (p r s : G) (w : Cb e f)
    (hp : p ≠ 0) (hc : IsCoprime p s) (hf : IsCoprime p f)
    (hn : nm w=p*s) (hw : p ∣ f*(w.x+w.y*r)+w.z*r^2)
    (hd : base e f p ∣ delta e f r * adj w) :
    pairI (φ (base e f p)) (φ w) = col φ (p,r) := by
  let L := φ.comp (base e f)
  let y := φ (delta e f r)
  have aux (t x z : 𝓞 K) (h : IsCoprime (L p) t) (he : t*x ∈ pairI (L p) z) :
      x ∈ pairI (L p) z := by
    obtain ⟨u,v,hv⟩ := h
    rw [← one_mul x,← hv,add_mul,mul_assoc v,mul_right_comm u]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (firstI _ _)) (Ideal.mul_mem_left _ _ he)
  change pairI (L p) (φ w) = pairI (L p) y
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [span_singleton_le_iff_mem]
  · apply aux (L f) _ _ (hf.map L)
    change φ (base e f f) * φ w ∈ _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd L hw)))
      (Ideal.mul_mem_right _ _ (secondI _ _))
  · apply aux (L s) _ _ (hc.map L)
    obtain ⟨z,hz⟩ := hd
    have H : L s * y = φ w * φ z := by
      apply mul_left_cancel₀ ((map_ne_zero_iff L (baseInj φ hi)).mpr hp)
      rw [← mul_assoc,← map_mul,← hn]
      change φ (base e f (nm w)) * φ (delta e f r) = φ (base e f p) * _
      simp only [← map_mul,← adj_id]
      rw [mul_right_comm,mul_assoc,hz,mul_left_comm w]
    rw [H]
    exact Ideal.mul_mem_right _ _ (secondI _ _)
end
end Cb

namespace Cb
open Ideal
variable {e f : G} {K : Type} [Field K] [NumberField K]

def dv (p x : G) : Bool :=
  let a := x * star p
  decide (p.norm ∣ a.re ∧ p.norm ∣ a.im)

lemma dvd_of (p x : G) (hp : p ≠ 0) (h : dv p x) : p ∣ x := by
  have hm := (mult p.norm (x*star p)).mpr (by unfold dv at h; unfold multiple; exact of_decide_eq_true h)
  rw [Zsqrtd.norm_eq_mul_conj] at hm
  exact (mul_dvd_mul_iff_right (star_ne_zero.mpr hp)).mp hm

lemma cp {x y : G} (h : Nat.Coprime x.norm.natAbs y.norm.natAbs) : IsCoprime x y := by
  have ht := (Int.isCoprime_iff_nat_coprime.mpr h).map (Int.castRingHom G)
  simp only [Int.coe_castRingHom,Zsqrtd.norm_eq_mul_conj] at ht
  exact ht.of_mul_left_left.of_mul_right_left

def total (l : List Lab) : G := (l.map Prod.fst).prod
lemma primeByNorm {x : G} (hx : x.norm.natAbs.Prime) : Prime x := by
  apply Irreducible.prime
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))

def valid (w : Cb e f) (t : Lab) : Bool :=
  let p := t.1
  let r := t.2
  let z := delta e f r * adj w
  decide (p ≠ 0 ∧ (Nat.Coprime p.norm.natAbs f.norm.natAbs ∨ p.norm.natAbs.Prime ∧ dv p f = false)) &&
    dv p (f*(w.x+w.y*r)+w.z*r^2) && dv p z.x && dv p z.y && dv p z.z

def row (w : Cb e f) (l : List Lab) : Bool :=
  decide (nm w = total l ∧ nm w ≠ 0 ∧
    l.Pairwise (fun a b => Nat.Coprime a.1.norm.natAbs b.1.norm.natAbs)) && l.all (valid w)

omit [NumberField K] in
lemma getCol (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (w : Cb e f)
    (t : Lab) (h : valid w t) (s : G) (hs : IsCoprime t.1 s) (hn : nm w=t.1*s) :
    pairI (φ (base e f t.1)) (φ w) = col φ t := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have H : IsCoprime t.1 f := hf.elim cp fun h =>
    by
      have hp' := primeByNorm (x:=t.1) h.1
      apply hp'.coprime_iff_not_dvd.mpr
      intro hd
      have hc := (mult t.1.norm (f*star t.1)).mp (by rw [Zsqrtd.norm_eq_mul_conj]; exact mul_dvd_mul hd dvd_rfl)
      have h0 : dv t.1 f = true := decide_eq_true hc
      exact Bool.noConfusion (h0.symm.trans h.2)
  apply pairOne φ hi _ _ s _ hp hs H hn (dvd_of _ _ hp h1)
  obtain ⟨x,hx⟩ := dvd_of _ _ hp h2
  obtain ⟨y,hy⟩ := dvd_of _ _ hp h3
  obtain ⟨z,hz⟩ := dvd_of _ _ hp h4
  refine ⟨⟨x,y,z⟩,?_⟩
  change _ = (⟨t.1,0,0⟩ : Cb e f)*⟨x,y,z⟩
  rw [times (⟨t.1,0,0⟩ : Cb e f)]
  apply Cb.eq <;> simp only [zero_mul,add_zero,mul_zero] <;> assumption

lemma cpTotal (x : G) (l : List Lab)
    (h : ∀ y ∈ l, Nat.Coprime x.norm.natAbs y.1.norm.natAbs) : IsCoprime x (total l) := by
  induction l with
  | nil => exact ⟨0,1,by simp [total]⟩
  | cons t l ih =>
    exact IsCoprime.mul_right (cp (h t List.mem_cons_self))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma relation [Cut K] (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (w : Cb e f) (l : List Lab) (h : row w l) :
    (l.map (fun t => cl (col φ t))).sum = 0 := by
  let P := φ.comp (base e f)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hw,hn,pw⟩,hv⟩ := h
  have aux (s : G) (hs : IsCoprime s (total l)) (hw' : nm w=total l*s) :
      (l.map (fun t => cl (col φ t))).sum = cl (pairI (P (total l)) (φ w)) := by
    clear hw
    induction l generalizing s with
    | nil =>
      simp only [total,List.map_nil,List.prod_nil,map_one,pairI,span_singleton_one,
        top_sup_eq,List.sum_nil]
      simpa using (cl_one (K:=K) 1).symm
    | cons t l ih =>
      rw [List.pairwise_cons] at pw
      have hc := cpTotal _ _ pw.1
      have T : total (t::l) = t.1 * total l := rfl
      rw [T] at hs hw' ⊢
      have hm := hc.mul_right hs.of_mul_right_left.symm
      have E := getCol φ hi w t (hv _ List.mem_cons_self) _ hm (by rw [hw',mul_assoc])
      have nz : pairI (P t.1) (φ w) * pairI (P (total l)) (φ w) ≠ 0 := by
        rw [← pairProd _ _ _ (hc.map P),← map_mul]
        intro hz
        have mem := firstI (P (t.1 * total l)) (φ w)
        rw [hz] at mem
        have he := (map_eq_zero_iff P (baseInj φ hi)).mp mem
        exact hn (by rw [hw',he,zero_mul])
      rw [List.map_cons,List.sum_cons,map_mul,pairProd _ _ _ (hc.map P),cl_mul nz]
      change pairI (P t.1) (φ w) = _ at E
      rw [E,ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) pw.2 (t.1*s)
        (hc.mul_left hs.of_mul_right_right) (by rw [hw',mul_comm t.1, mul_assoc])]
  rw [aux 1 ⟨1,0,by simp⟩ (by rw [mul_one,hw]),← hw]
  change cl (pairI (φ (base e f (nm w))) (φ w)) = 0
  rw [← adj_id,map_mul,pairI,sup_eq_right.mpr ((span_singleton_le_iff_mem _).mpr
    (mem_span_singleton.mpr (dvd_mul_right _ _))),cl_one]
end Cb

namespace Cb
abbrev Entry := Lab × ℤ × ℤ
abbrev Pair := ℤ × ℤ
def empty : Entry := ((1,0),0,0)
end Cb
namespace Cb
lemma enc_g (x : G) : (enc x).g = x := by
  apply Zsqrtd.ext <;> simp only [enc,D.g] <;> omega
lemma pl_g (x y : D) : (pl x y).g = x.g + y.g := by
  apply Zsqrtd.ext <;> simp [pl,D.g] <;> ring
lemma mi_g (x y : D) : (mi x y).g = x.g - y.g := by
  apply Zsqrtd.ext <;> simp [mi,D.g] <;> ring
lemma tm_g (x y : D) : (tm x y).g = x.g * y.g := by
  apply Zsqrtd.ext <;> simp [tm,D.g] <;> ring
lemma cub_g (x : D) : (cubD x).g = x.g^3 := by rw [cubD,tm_g,tm_g];ring
lemma dn_g (x : D) : dn x = x.g.norm.natAbs := by
  have hh : x.g.norm = (↑(x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d) : ℤ) -
      ↑(2*(x.a*x.b+x.c*x.d)) := by
    simp [Zsqrtd.norm_def,D.g]
    ring
  have h := GaussianInt.norm_nonneg x.g
  rw [hh] at h ⊢
  unfold dn
  omega
lemma same_g {x y : D} (h : sameD x y) : x.g = y.g := by
  simp only [sameD,Bool.and_eq_true,beq_iff_eq] at h
  apply Zsqrtd.ext <;> simp only [D.g] <;> omega
lemma div_g (p w : D) : divD p w = dv p.g w.g := by
  have hm (a b q : ℕ) : (a % q == b % q) = decide ((q:ℤ) ∣ (a:ℤ)-b) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← Nat.modEq_iff_dvd]
    exact Nat.ModEq.comm
  have hg : (⟨p.a,p.b,p.d,p.c⟩ : D).g = star p.g := by
    apply Zsqrtd.ext <;> simp [D.g]
  have hh : (dn p : ℤ)=p.g.norm := by rw [dn_g,GaussianInt.abs_natCast_norm]
  unfold divD dv
  dsimp only
  rw [hm,hm,hh,← hg,← tm_g]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq];rfl

def labD (n : ℕ) : Lab := ((pole n).g,(zeroD n).g)
def unpackD (n : ℕ) : Entry := (labD n,(c1 n:ℤ)-1024,(c2 n:ℤ)-1024)
def readAt (d : Deck) (i : ℕ) := unpackD (slot d i)
def entries (d : Deck) : List Entry := (List.range (d.2+1)).map (readAt d)

lemma cpD_g {p f : D} (h : cpD p f) :
    Nat.Coprime p.g.norm.natAbs f.g.norm.natAbs ∨ p.g.norm.natAbs.Prime ∧ dv p.g f.g = false := by
  simp only [cpD,Bool.or_eq_true,Bool.and_eq_true,dn_g,div_g,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true'] at h
  exact h

lemma copD {p f : D} (h : cpD p f) : IsCoprime p.g f.g := by
  rcases cpD_g h with h|⟨h,t⟩
  · exact cp h
  have hp := primeByNorm (x:=p.g) h
  exact hp.coprime_iff_not_dvd.mpr fun hd => by
    have h0 : dv p.g f.g = true := decide_eq_true ((mult p.g.norm (f.g*star p.g)).mp (by
      rw [Zsqrtd.norm_eq_mul_conj];exact mul_dvd_mul hd dvd_rfl))
    simp [t] at h0

lemma dv_true {p z : G} (h : p ∣ z) : dv p z = true :=
  decide_eq_true ((mult p.norm (z*star p)).mp (by
    rw [Zsqrtd.norm_eq_mul_conj];exact mul_dvd_mul h dvd_rfl))

set_option maxHeartbeats 1000000 in
lemma cheap {e f : G} (w : Cb e f) (p r : G) (hn : p ∣ nm w)
    (hc : IsCoprime p (adj w).z)
    (h : p ∣ f*(adj w).y-r*(adj w).z) :
    p ∣ f*(w.x+w.y*r)+w.z*r^2 ∧ p ∣ (delta e f r * adj w).x ∧
    p ∣ (delta e f r * adj w).y ∧ p ∣ (delta e f r * adj w).z := by
  let a := (adj w).x
  let b := (adj w).y
  let c := (adj w).z
  have H : p ∣ a-r*b := by
    apply hc.dvd_of_dvd_mul_left
    have ht : c*(a-r*b) = b*(f*b-r*c) - nm w*w.z := by
      dsimp [a,b,c,adj,nm];ring
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hn _)
  have K : p ∣ e*f*c-r*a := by
    apply hc.dvd_of_dvd_mul_left
    have ht : c*(e*f*c-r*a) = a*(f*b-r*c) + nm w*(w.y*f) := by
      dsimp [a,b,c,adj,nm];ring
    rw [ht]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hn _)
  refine ⟨?_,?_,?_,?_⟩
  · apply hc.dvd_of_dvd_mul_left
    have ht : c*(f*(w.x+w.y*r)+w.z*r^2) =
        -(f*w.z)*(a-r*b) - (f*w.y+w.z*r)*(f*b-r*c) := by
      dsimp [a,b,c,adj];ring
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_right H _) (dvd_mul_of_dvd_right h _)
  · convert K using 1
    simp [delta,times,a,c];ring
  · convert H using 1
    simp [delta,times,a,b];ring
  · convert h using 1
    simp [delta,times];ring
end Cb
namespace Cb
variable {e f : G}
lemma fastOne (w : Cb e f) {F B C : D} (hf : F.g=f)
    (hb : B.g=f*(adj w).y) (hc : C.g=(adj w).z) (h : ℕ)
    (hn : (pole h).g ∣ nm w) (ht : fastVal F B C h) : valid w (labD h) := by
  let p := (pole h).g
  let r := (zeroD h).g
  simp only [fastVal,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,dn_g] at ht
  simp only [valid,labD,Bool.and_eq_true]
  have nz : p ≠ 0 := by
    intro hh
    have z : (pole h).g.norm.natAbs=0 := by rw [show (pole h).g=0 from hh];decide
    rcases ht with ht|ht
    · omega
    · exact ht.1.1.1 z
  rcases ht with hu|⟨⟨⟨_,hp⟩,hp'⟩,hd⟩
  · have u : IsUnit p := Zsqrtd.norm_eq_one_iff.mp (by
      have h0 := GaussianInt.norm_nonneg p
      change p.norm.natAbs = 1 at hu
      omega)
    exact ⟨⟨⟨⟨decide_eq_true ⟨nz,Or.inl (by rw [hu];exact Nat.coprime_one_left _)⟩,
      dv_true u.dvd⟩,dv_true u.dvd⟩,dv_true u.dvd⟩,dv_true u.dvd⟩
  · have H := cpD_g hp
    rw [hf] at H
    have H' := copD hp'
    rw [hc] at H'
    rw [div_g,mi_g,tm_g,hb,hc] at hd
    obtain ⟨h1,h2,h3,h4⟩ := cheap w p r hn H' (dvd_of _ _ nz hd)
    exact ⟨⟨⟨⟨decide_eq_true ⟨nz,H⟩,dv_true h1⟩,dv_true h2⟩,dv_true h3⟩,dv_true h4⟩

def rowW (e f : G) (n : ℕ) : Cb e f :=
  ⟨(pickD n).g,(pickD (n/65536)).g,(pickD (n/4294967296)).g⟩

set_option maxHeartbeats 1500000 in
lemma fastGood (n i j k l : ℕ)
    (h : fastRow (enc e) (enc f) n i j k l) :
    row (rowW e f n) [labD i,labD j,labD k,labD l] := by
  let w := rowW e f n
  let x := pickD n
  let y := pickD (n/65536)
  let z := pickD (n/4294967296)
  let F := enc f
  let B := tm F (mi (tm (enc e) (tm z z)) (tm x y))
  let C := mi (tm F (tm y y)) (tm x z)
  have hb : B.g=f*(adj w).y := by simp only [B,F,tm_g,mi_g,enc_g,w,rowW,adj,pow_two,x,y,z]
  have hc : C.g=(adj w).z := by simp only [C,F,tm_g,mi_g,enc_g,w,rowW,adj,pow_two,x,y,z]
  simp only [fastRow,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨H,pq⟩,qr⟩,rs⟩,hi⟩,hj⟩,hk⟩,hl⟩ := h
  have he := same_g H
  simp only [tm_g,pl_g,mi_g,cub_g,enc_g,show threeD.g=(3:G) by decide] at he
  let a := (pole i).g
  let b := (pole j).g
  let c := (pole k).g
  let d := (pole l).g
  have hw : nm w=a*b*c*d := by
    dsimp [w,rowW,nm,a,b,c,d]
    linear_combination he
  have help (t : ℕ) (ht : (pole t).g ∣ nm w) := fastOne w (enc_g f) hb hc t ht
  have vi := help i (by rw [hw];exact ⟨b*c*d,by dsimp [a];ring⟩) hi
  have vj := help j (by rw [hw];exact ⟨a*c*d,by dsimp [b];ring⟩) hj
  have vk := help k (by rw [hw];exact ⟨a*b*d,by dsimp [c];ring⟩) hk
  have vl := help l (by rw [hw];exact ⟨a*b*c,by dsimp [d];ring⟩) hl
  have nz (t : ℕ) (ht : valid w (labD t)) : (pole t).g ≠ 0 := by
    simp only [valid,labD,Bool.and_eq_true] at ht
    exact (of_decide_eq_true ht.1.1.1.1).1
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_nil]
  refine ⟨⟨?_,?_,?_⟩,vi,vj,vk,vl,trivial⟩
  · rw [hw];simp only [total,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,labD,
      mul_one,mul_assoc,a,b,c,d]
  · rw [hw];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nz i vi) (nz j vj)) (nz k vk)) (nz l vl)
  · simp only [dn_g] at pq qr rs
    obtain ⟨⟨p1,p2⟩,p3⟩ := Nat.coprime_mul_iff_right.mp (show (dn (pole i)).Coprime
      ((dn (pole j)*dn (pole k))*dn (pole l)) from by simp only [dn_g];exact pq) |>.imp_left
        Nat.coprime_mul_iff_right.mp
    have q1 := Nat.coprime_mul_iff_right.mp (show ((pole j).g.norm.natAbs).Coprime
      ((pole k).g.norm.natAbs*(pole l).g.norm.natAbs) from qr)
    simp only [dn_g] at p1 p2 p3
    simp [labD,List.pairwise_cons]
    exact ⟨⟨p1,p2,p3⟩,q1,rs⟩
end Cb
namespace Cb
def weights {e f : G} (w : Cb e f) (s : Lab) (a b c : Entry) : Entry :=
  if row w [s,a.1,b.1,c.1] then (s,-(a.2+b.2+c.2)) else empty

def item (e f : G) (d : Deck) (i n : ℕ) : Entry :=
  let a := readAt d (ix n)
  let b := readAt d (jx n)
  let c := readAt d (kx n)
  let w : Cb e f := ⟨⟨(n % 256:ℕ)-(128:ℤ),(n/256 % 256:ℕ)-(128:ℤ)⟩,
    ⟨(n/65536 % 256:ℕ)-(128:ℤ),(n/16777216 % 256:ℕ)-(128:ℤ)⟩,
    ⟨(n/4294967296 % 256:ℕ)-(128:ℤ),(n/1099511627776 % 256:ℕ)-(128:ℤ)⟩⟩
  weights w (readAt d i).1 a b c
def stepEnd (e f : G) (d : Deck) (a : ℕ × ℕ) : Pair :=
  let t := if a.1 = 0 then empty else item e f d a.2 a.1
  let s := readAt d a.2
  if t.1 = s.1 then t.2-s.2 else 0
def proveBoth (x y : Pair) : Bool :=
  decide ((x.1*y.2-x.2*y.1).natAbs.Coprime 5)
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K] [Cut K]
  (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
def sound (x y : H K) (a : Entry) : Prop :=
  cl (col φ a.1) = a.2.1 • x + a.2.2 • y

lemma empty_ok (x y : H K) : sound φ x y empty := by
  simp only [sound,empty,zero_smul,add_zero,col,pairI,map_one,Ideal.span_singleton_one,top_sup_eq]
  simpa using (cl_one (K:=K) 1)

variable {x y : H K} {l : List Entry}
def linV (x y : H K) (v : Pair) := v.1 • x + v.2 • y

lemma solve (a b : Pair) (h : proveBoth a b)
    (ha : linV x y a=0) (hb : linV x y b=0) : x=0 ∧ y=0 := by
  have hc : IsCoprime (a.1*b.2-a.2*b.1) (5:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (of_decide_eq_true h)
  obtain ⟨u,v,hu⟩ := hc
  have aux (z : H K) (hz : (a.1*b.2-a.2*b.1) • z=0) : z=0 := by
    have h5 : (5:ℤ) • z=0 := by exact_mod_cast five z
    calc
      _ = (u*(a.1*b.2-a.2*b.1)+v*5) • z := by rw [hu,one_smul]
      _ = 0 := by erw [add_smul,mul_smul,mul_smul,hz,h5,smul_zero,smul_zero,add_zero]
  constructor
  · apply aux
    calc
      _ = b.2 • linV x y a - a.2 • linV x y b := by unfold linV; module
      _ = 0 := by simp [ha,hb]
  · apply aux
    calc
      _ = a.1 • linV x y b - b.1 • linV x y a := by unfold linV; module
      _ = 0 := by simp [ha,hb]

include hi
lemma rowOK (w : Cb e f) (s : Lab) (a b c : Entry)
    (ha : sound φ x y a) (hb : sound φ x y b) (hc : sound φ x y c) :
    sound φ x y (weights w s a b c) := by
  unfold weights
  split
  next h =>
    have r := relation φ hi _ _ h
    unfold sound at *
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ha,hb,hc] at r
    simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,neg_smul,add_smul]
    rw [eq_neg_of_add_eq_zero_left r]
    abel
  next => exact empty_ok _ _ _

lemma recalc (d : Deck) (i n : ℕ)
    (h : ∀ k < i, sound φ x y (readAt d k)) (hs : testD (enc e) (enc f) d i n) :
    sound φ x y (readAt d i) := by
  simp only [testD,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,u⟩,v⟩,hw⟩ := hs
  have hw' := fastGood _ _ _ _ _ hw
  have base := rowOK φ hi (rowW e f n) (labD (slot d i)) _ _ _ (h _ ha) (h _ hb) (h _ hc)
  unfold weights at base
  erw [ite_eq_left hw'] at base
  have relation : readAt d i = (labD (slot d i),
      -((readAt d (ix n)).2+(readAt d (jx n)).2+(readAt d (kx n)).2)) := by
    simp only [readAt,unpackD,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,
      Prod.ext_iff]
    exact ⟨trivial,by omega,by omega⟩
  rw [relation]
  exact base

lemma advance (d : Deck) (i j : ℕ) (w : Walk e f d i j)
    (h : ∀ k < i, sound φ x y (readAt d k)) : ∀ k < j, sound φ x y (readAt d k) := by
  apply w (fun a => ∀ k < a, sound φ x y (readAt d k)) h
  intro a b l
  induction l generalizing a with
  | nil =>
    intro hs ha k hk
    rw [march,decide_eq_true_eq] at hs
    exact ha k (hk.trans_le hs)
  | cons n l ih =>
    intro hs ha
    rw [march,Bool.and_eq_true] at hs
    apply ih _ hs.2
    intro k hk
    by_cases he : k = a
    · subst k; exact recalc φ hi _ _ _ ha hs.1
    · exact ha _ (by omega)

omit hi in
lemma grab_ok (d : Deck) (k : ℕ) : readAt d k=empty ∨ readAt d k ∈ entries d := by
  by_cases h : k ≤ d.2
  · exact .inr (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)
  left
  unfold readAt slot
  rw [ite_eq_left (by simp [show d.2 < k by omega])]
  rfl

lemma last_ok (d : Deck) (h : ∀ k, sound φ x y (readAt d k)) (a : ℕ × ℕ) :
    linV x y (stepEnd e f d a)=0 := by
  have H : sound φ x y (if a.1=0 then empty else item e f d a.2 a.1) := by
    split
    · exact empty_ok _ _ _
    · exact rowOK φ hi _ _ _ _ _ (h _) (h _) (h _)
  have Gt := h a.2
  unfold sound at H Gt
  unfold stepEnd
  dsimp only
  by_cases he : (if a.1=0 then empty else item e f d a.2 a.1).1 = (readAt d a.2).1
  · rw [ite_eq_left he]
    rw [he,Gt] at H
    simp only [linV,Prod.fst_sub,Prod.snd_sub,sub_smul]
    rw [sub_add_sub_comm, H, sub_self]
  · rw [ite_eq_right he];simp [linV]

def matrixOK (e f : G) (d : Deck) (a b : ℕ × ℕ) (loose : Bool) : Bool :=
  decide ((readAt d 1).2 = (1,0) ∧ (readAt d 2).2 = (0,1)) &&
    proveBoth (stepEnd e f d a) (if loose then (1,0) else stepEnd e f d b)

set_option maxHeartbeats 1600000 in
lemma kill (d : Deck) (t : ℕ) (rs : Walk e f d t (d.2+1)) (a b : ℕ × ℕ)
    (loose : Bool) (q : matrixOK e f d a b loose)
    (hz : loose = true → cl (col φ (readAt d 1).1) = 0)
    (more : ∀ i, 3 ≤ i → i < t → (readAt d i).2 = (0,0) ∧ cl (col φ (readAt d i).1)=0) :
    ∀ s ∈ entries d, cl (col φ s.1)=0 := by
  let x := cl (col φ (readAt d 1).1)
  let y := cl (col φ (readAt d 2).1)
  simp only [matrixOK,Bool.and_eq_true,decide_eq_true_eq] at q
  have H : ∀ k, sound φ x y (readAt d k) := by
    intro k
    by_cases hk : k ≤ d.2
    · apply advance φ hi _ _ _ rs _ k (by omega)
      intro i h
      by_cases hm : 3 ≤ i
      · obtain ⟨h1,h2⟩ := more i hm h
        simp [sound,h1,h2]
      interval_cases i
      · rw [show readAt d 0 = empty by unfold readAt slot;rw [ite_eq_left (by simp)];rfl]; exact empty_ok _ _ _
      · simp [sound,q.1.1,x]
      · simp [sound,q.1.2,y]
    · have h' : readAt d k = empty := by
        unfold readAt slot
        rw [ite_eq_left (by simp [show d.2 < k by omega])]
        rfl
      rw [h']
      exact empty_ok _ _ _
  have hy' : linV x y (if loose then (1,0) else stepEnd e f d b) = 0 := by
    split
    next h => simp [linV,x,hz h]
    next => exact last_ok φ hi _ H b
  obtain ⟨hx,hy⟩ := solve _ _ q.2 (last_ok φ hi _ H a) hy'
  intro s hs
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
  have ht := H k
  simpa only [sound,hx,hy,smul_zero,add_zero] using ht
end
end Cb
namespace Cb
noncomputable section
open Ideal
variable {K : Type} [Field K] [NumberField K] [Cut K] {e f : G}
structure Least (P : Ideal (𝓞 K)) : Prop where
  pr : Prime P
  nz : cl P ≠ 0
  min : ∀ J : Ideal (𝓞 K), cl J ≠ 0 → absNorm P ≤ absNorm J

lemma clbig {P : Ideal (𝓞 K)} (h : cl P ≠ 0) : 1 < absNorm P := by
  have hp : absNorm P ≠ 0 := fun hz => h (by rw [absNorm_eq_zero_iff.mp hz];exact clzero)
  have hn : absNorm P ≠ 1 := fun hz => h (by rw [absNorm_eq_one_iff.mp hz];simpa using cl_one (K:=K) 1)
  omega

lemma least {I : Ideal (𝓞 K)} (h : cl I ≠ 0) :
    ∃ P : Ideal (𝓞 K), Least P ∧ absNorm P ≤ absNorm I := by
  classical
  have h0 : ∃ n : ℕ, ∃ J : Ideal (𝓞 K), cl J ≠ 0 ∧ absNorm J = n := ⟨_,I,h,rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec h0
  have m (J : Ideal (𝓞 K)) (hj : cl J ≠ 0) : absNorm P ≤ absNorm J :=
    he.le.trans (Nat.find_min' h0 ⟨_,hj,rfl⟩)
  refine ⟨P,⟨?_,hp,m⟩,m _ h⟩
  apply Irreducible.prime
  refine ⟨fun hu => (clbig hp).ne' (absNorm_eq_one_iff.mpr (isUnit_iff.mp hu)),?_⟩
  intro a b hab
  have hn : a*b ≠ 0 := fun h' => hp (by rw [hab,h']; exact clzero)
  have ht := cl_mul hn
  rw [← hab] at ht
  have heq : absNorm P = absNorm a * absNorm b := by rw [hab,map_mul]
  by_cases ha : cl a = 0
  · rw [ha,zero_add] at ht
    have hb := ht ▸ hp
    have hh := m b hb
    rw [heq] at hh
    have h1 : absNorm a ≤ 1 := by nlinarith [clbig hb]
    have ht := clbig hp
    exact .inl (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by
      have hn : absNorm a ≠ 0 := by intro hz;rw [hz,zero_mul] at heq;omega
      omega)))
  · have hh := m a ha
    rw [heq] at hh
    have hb : absNorm b ≠ 0 := by intro hz; exact (right_ne_zero_of_mul hn) (absNorm_eq_zero_iff.mp hz)
    have h1 : absNorm b ≤ 1 := by nlinarith [clbig ha]
    exact .inr (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by omega)))

lemma bigField {k L : Type} [Field k] [Field L] [Finite L] (f : k →+* L)
    (h : ¬Function.Surjective f) : Nat.card k * Nat.card k ≤ Nat.card L := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun t : k × k => f t.1+f t.2*v)
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change f a+f b*v = f c+f d*v at h
  by_cases ht : d=b
  · subst d
    exact Prod.ext (f.injective (add_right_cancel h)) rfl
  exfalso
  apply hv
  refine ⟨(a-c)/(d-b),?_⟩
  rw [map_div₀,map_sub,map_sub,div_eq_iff (sub_ne_zero.mpr (f.injective.ne ht))]
  linear_combination h

lemma gsize (p : G) : Nat.card (G ⧸ span {p}) = p.norm.natAbs := by
  let _ : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
  let _ : Module.Free ℤ G := Module.Free.of_equiv gcoord.symm
  rw [← absNorm_eq_natCard,absNorm_span_singleton,gnorm]

variable {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
  (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6)
abbrev gpMap (φ : Cb e f →+* 𝓞 K) := φ.comp (base e f)

lemma below (h : Least P) :
    ∃ p : G, Prime p ∧ span {p} = comap (gpMap φ) P := by
  have hP := isPrime_of_prime h.pr
  let I := comap (gpMap φ) P
  obtain ⟨p,hp⟩ := (inferInstance : I.IsPrincipal)
  change I=span {p} at hp
  have hmp : (absNorm P:G) ∈ I := by
    change gpMap φ (absNorm P:G) ∈ P
    rw [map_natCast]
    exact absNorm_mem P
  have hx : p ≠ 0 := by
    intro hz
    rw [hp,hz,span_singleton_eq_bot.mpr rfl] at hmp
    have hx' : absNorm P=0 := Nat.cast_eq_zero.mp (show (absNorm P:G)=0 from hmp)
    have := clbig h.nz
    omega
  exact ⟨p,(span_singleton_prime hx).mp (hp ▸ comap_isPrime (gpMap φ) P),hp.symm⟩

include hi hs hd
omit [Cut K] in
lemma baseNorm (p : G) : absNorm (span {gpMap φ p}) = p.norm.natAbs^3 := by
  rw [absNorm_span_singleton]
  have hh := (transfer φ hi hs hd (base e f p)).2
  rw [RingHom.comp_apply,hh]
  change (nm (⟨p,0,0⟩:Cb e f)).norm.natAbs = _
  simp [nm,show (p^3).norm=p.norm^3 from map_pow Zsqrtd.normMonoidHom _ _]

lemma residue (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P) :
    absNorm P = p.norm.natAbs ∧ Function.Surjective ((Ideal.Quotient.mk P).comp (gpMap φ)) := by
  have hP := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field (span {p})
  let g := quotientMap P (gpMap φ) hb.le
  have card := Nat.card_le_card_of_injective g g.injective
  rw [gsize,← absNorm_eq_natCard] at card
  by_cases hg : Function.Surjective g
  · have he := Nat.card_congr (Equiv.ofBijective g ⟨g.injective,hg⟩)
    rw [gsize,← absNorm_eq_natCard] at he
    refine ⟨he.symm,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hg y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z,rfl⟩
  have ht := bigField g hg
  rw [gsize,← absNorm_eq_natCard] at ht
  have hpP : gpMap φ p ∈ P := by
    change p ∈ comap (gpMap φ) P
    rw [← hb]
    exact mem_span_singleton_self _
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hpP)
  have hn : P*I ≠ 0 := by
    rw [← hI]
    exact mt span_singleton_eq_bot.mp (map_ne_zero_iff _ (baseInj φ hi) |>.mpr hp.ne_zero)
  have H := cl_mul hn
  rw [← hI,cl_one] at H
  have hi' : cl I ≠ 0 := by intro hz; rw [hz,add_zero] at H; exact h.nz H.symm
  have hiN := h.min I hi'
  have hn' := baseNorm φ hi hs hd p
  rw [hI,map_mul] at hn'
  have hq : p.norm.natAbs > 1 := by
    have ht' := clbig h.nz
    by_contra! ha
    have hh := Nat.pow_le_pow_left ha 3
    have hi'' := clbig hi'
    nlinarith
  have hq' : p.norm.natAbs*p.norm.natAbs ≤ absNorm I := ht.trans hiN
  have ht'' := Nat.mul_le_mul ht hq'
  rw [hn'] at ht''
  exact False.elim ((pow_lt_pow_right₀ hq (by decide : 3<4)).not_ge (by convert ht'' using 1;ring))

omit [NumberField K] [Cut K] hi hs hd in
lemma vanish_base (p : G) (hb : span {p}=comap (gpMap φ) P) (x : G) :
    gpMap φ x ∈ P ↔ p ∣ x := by
  rw [← mem_comap,← hb,mem_span_singleton]

omit hi hs hd in
omit [Cut K] in
lemma sameIdeal {I J : Ideal (𝓞 K)} (h : I ≤ J) (hN : absNorm I = absNorm J) (hn : J ≠ ⊥) :
    I = J := by
  obtain ⟨t,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hN
  have ht : absNorm t = 1 := mul_left_cancel₀ (absNorm_eq_zero_iff.not.mpr hn)
    (hN.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp ht,← Ideal.one_eq_top,mul_one]

omit hi hs hd in
lemma three_cl (h : Least P) (x : 𝓞 K) (hx : P^3 = span {x}) : False := by
  have H := cl_one x
  rw [← hx,pow_succ,sq,cl_mul (mul_ne_zero (mul_ne_zero h.pr.ne_zero h.pr.ne_zero) h.pr.ne_zero),
    cl_mul (mul_ne_zero h.pr.ne_zero h.pr.ne_zero)] at H
  have h5 := five (cl P)
  apply h.nz
  calc
    _ = (cl P + cl P + cl P) + (cl P + cl P + cl P) - (5:ℕ) • cl P := by abel
    _ = 0 := by rw [h5,H];simp

lemma ramElim (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (x y : 𝓞 K) (hx : x^3=gpMap φ p * y) (hy : y ∉ P) : False := by
  have hm := isPrime_of_prime h.pr
  have h1 := (vanish_base φ p hb p).mpr dvd_rfl
  have h2 : x ∈ P := (hm.pow_mem_iff_mem 3 (by decide)).mp
    (by rw [hx];exact Ideal.mul_mem_right _ _ h1)
  have cp : IsCoprime P (span {y}) := by
    rw [isCoprime_iff_sup_eq]
    by_contra hn
    have ht := (hm.isMaximal h.pr.ne_zero).eq_of_le hn (show P ≤ P ⊔ span {y} from le_sup_left)
    exact hy ((span_singleton_le_iff_mem _).mp (le_trans le_sup_right ht.ge))
  have h3 : P^3 ∣ span {gpMap φ p} := by
    apply cp.pow_left.dvd_of_dvd_mul_right
    rw [span_singleton_mul_span_singleton,← hx,← span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h2)) _
  apply three_cl h (gpMap φ p)
  symm
  apply sameIdeal (Ideal.dvd_iff_le.mp h3)
  · rw [baseNorm φ hi hs hd,map_pow,(residue φ hi hs hd h p hp hb).1]
  · exact pow_ne_zero _ h.pr.ne_zero

end
end Cb
namespace Cb
open Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Cut K] {e f : G}
  {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K)

omit [Cut K] in
lemma minNorm (p : G) (hp : Prime p) (I : Ideal (𝓞 K))
    (hin : Function.Injective φ) (hm : gpMap φ p ∈ I) (hn : I ≠ ⊤) :
    p.norm.natAbs ≤ absNorm I := by
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field (span {p})
  let _ : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
  let g := quotientMap I (gpMap φ) (I:=span {p}) ((span_singleton_le_iff_mem _).mpr hm)
  have hi : I ≠ ⊥ := by
    intro h
    rw [h] at hm
    exact hp.ne_zero ((map_eq_zero_iff _ (baseInj φ hin)).mp hm)
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hi
  rw [absNorm_eq_natCard,← gsize]
  exact Nat.card_le_card_of_injective g g.injective

omit [NumberField K] [Cut K] in
lemma cubePair (x y : 𝓞 K) (h : x ∣ y^3) : pairI x y ^ 3 ≤ span {x} := by
  let I : Ideal (𝓞 K) := span {x}
  let J : Ideal (𝓞 K) := span {y}
  change (I ⊔ J)^3 ≤ I
  have aux : J^3 ≤ I := by
    unfold I J
    rw [span_singleton_pow,span_singleton_le_iff_mem,mem_span_singleton];exact h
  rw [pow_succ,sq] at aux ⊢
  rw [Ideal.sup_mul,Ideal.sup_mul,Ideal.mul_sup J,Ideal.sup_mul]
  exact sup_le (Ideal.mul_le_left.trans Ideal.mul_le_left)
    (sup_le (Ideal.mul_le_left.trans Ideal.mul_le_right)
      (by rw [Ideal.mul_sup];exact sup_le Ideal.mul_le_right aux))

lemma lowElim (hin : Function.Injective φ) (h : Least P) (p : G) (hp : Prime p)
    (n : absNorm P=p.norm.natAbs) (hb : gpMap φ p ∈ P)
    (N : absNorm (span {gpMap φ p})=p.norm.natAbs^3)
    (x : 𝓞 K) (hx : gpMap φ p ∣ x^3) (hx' : x ≠ 0)
    (hs : (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) < p.norm.natAbs^2 ∨
      (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) ≤ p.norm.natAbs^2 ∧
        cl (pairI ((gpMap φ p)^2) x) = 0) : False := by
  let A := gpMap φ p
  let I := pairI A x
  have h1 : A ∈ I := firstI _ _
  have h2 : x ∈ I := secondI _ _
  have hi : I ≤ P := by
    apply sup_le ((span_singleton_le_iff_mem _).mpr hb)
    apply (span_singleton_le_iff_mem _).mpr
    exact ((isPrime_of_prime h.pr).pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx hb)
  have h0 : I ≠ 0 := by intro hh; rw [hh] at h2;exact hx' h2
  obtain ⟨R,hR⟩ := Ideal.dvd_iff_le.mpr hi
  obtain ⟨S,hS⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h1)
  have hN : absNorm I = p.norm.natAbs * absNorm R := by rw [hR,map_mul,n]
  have hP : 1 < p.norm.natAbs := n ▸ clbig h.nz
  by_cases hr : R=⊤
  · have iP : I=P := by rw [hR,hr,← Ideal.one_eq_top,mul_one]
    apply three_cl h A
    rw [← iP]
    exact sameIdeal (cubePair _ _ hx) (by rw [map_pow,N,iP,n]) (by
      intro hz; rw [hz,absNorm_bot] at N;exact (pow_ne_zero 3 (by omega)) N.symm)
  have hR' := minNorm φ p hp R hin ((show I ≤ R by rw [hR];exact Ideal.mul_le_right) h1) hr
  have BIG : p.norm.natAbs ^ 2 ≤ absNorm I := by rw [hN,sq];gcongr
  have hsn : absNorm I * absNorm S=p.norm.natAbs^3 := by rw [← map_mul,← hS];exact N
  let D := pairI (A^2) x
  have hd : D ≤ I := sup_le ((span_singleton_le_iff_mem _).mpr (by
    rw [sq]; exact I.mul_mem_right _ h1)) le_sup_right
  have hn : D ≠ 0 := by
    intro hz
    have ht : x ∈ D := secondI _ _
    rw [hz] at ht
    exact hx' ht
  have h1' : absNorm I ≤ absNorm D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn)) (absNorm_dvd_absNorm_of_le hd)
  have h2' : absNorm D ∣ (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) := by
    rw [← N,← map_pow,span_singleton_pow]
    exact Nat.dvd_gcd (absNorm_dvd_absNorm_of_le le_sup_right)
      (absNorm_dvd_absNorm_of_le le_sup_left)
  have h3' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by positivity)) h2'
  rcases hs with hs | ⟨hs,hz⟩
  · exact hs.not_ge (BIG.trans (h1'.trans h3'))
  have ed := sameIdeal hd (((h3'.trans hs).trans BIG).antisymm h1') h0
  have hI : cl I=0 := (congrArg cl ed.symm).trans hz
  have hsnz : S ≠ ⊤ := by
    intro ht
    rw [ht,← Ideal.one_eq_top,map_one,mul_one] at hsn
    have u := h1'.trans (h3'.trans hs)
    rw [hsn] at u
    exact (pow_lt_pow_right₀ hP (by decide : 2 < 3)).not_ge u
  have hS1 : S.IsMaximal ∧ absNorm S = p.norm.natAbs ∧ I ≤ S := by
    have sm : A ∈ S := (show I*S ≤ S from Ideal.mul_le_right) (by rw [← hS];exact mem_span_singleton_self _)
    have hl : absNorm S ≤ p.norm.natAbs := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega) 2 : 0 < p.norm.natAbs ^ 2)
      rw [← pow_succ]
      exact (Nat.mul_le_mul_right _ BIG).trans hsn.le
    obtain ⟨M,hM,hMS⟩ := Ideal.exists_le_maximal S hsnz
    have hs0 : S ≠ ⊥ := by intro ht;rw [ht,absNorm_bot,mul_zero] at hsn;exact (pow_ne_zero 3 (by omega)) hsn.symm
    have hm := minNorm φ p hp M hin (hMS sm) hM.ne_top
    have eq := sameIdeal hMS ((hl.trans hm).antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs0))
        (absNorm_dvd_absNorm_of_le hMS)))
      (by intro hz;exact hs0 (le_bot_iff.mp (hz ▸ hMS)))
    subst M
    refine ⟨hM,hl.antisymm hm,?_⟩
    apply sup_le ((span_singleton_le_iff_mem _).mpr sm)
    exact (span_singleton_le_iff_mem _).mpr ((hM.isPrime.pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx sm))
  obtain ⟨hM,hns,hIS⟩ := hS1
  have sn : S ≠ 0 := by intro hh;rw [hh,map_zero] at hns;omega
  have hz : cl S = 0 := by
    have t := cl_one A
    rw [hS,cl_mul (mul_ne_zero h0 sn),hI,zero_add] at t
    exact t
  have hrn : absNorm R=p.norm.natAbs := by
    rw [hN,hns,mul_right_comm,show p.norm.natAbs^3=p.norm.natAbs*p.norm.natAbs*p.norm.natAbs by ring] at hsn
    exact mul_left_cancel₀ (by positivity) hsn
  rw [hR] at hIS
  rcases (prime_of_isPrime sn hM.isPrime).dvd_or_dvd (Ideal.dvd_iff_le.mpr hIS) with h'|h'
  · exact h.nz ((congrArg cl (sameIdeal (Ideal.dvd_iff_le.mp h') (n.trans hns.symm) sn)).trans hz)
  · have er := sameIdeal (Ideal.dvd_iff_le.mp h') (hrn.trans hns.symm) sn
    rw [hR,cl_mul (by rw [← hR]; exact h0),er,hz,add_zero] at hI
    exact h.nz hI
end
end Cb
namespace Cb
open Ideal
variable {K : Type} [Field K] [NumberField K] [Cut K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

lemma threePrime : Prime (3 : G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

include hi hs hd

lemma avoidThree (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (r : G) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs ∧
      ((e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
        (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81 ∧ cl (col φ (9,r)) = 0)) :
    ¬ p ∣ 3 := by
  intro hc
  have h3 : span ({(3:G)}:Set G)=comap (gpMap φ) P := by
    rw [← hb]
    apply (span_singleton_prime threePrime.ne_zero |>.mpr threePrime |>.isMaximal
      (mt span_singleton_eq_bot.mp threePrime.ne_zero)).eq_of_le
        (mt Ideal.isUnit_iff.mpr (by simpa [Ideal.span_singleton_eq_top] using hp.not_isUnit))
    rw [span_singleton_le_iff_mem,mem_span_singleton]
    exact hc
  let w := delta e f r
  have H : absNorm (span {φ w})=(e*f^2-r^3).norm.natAbs := by
    rw [absNorm_span_singleton,(transfer φ hi hs hd _).2,
      show nm w=e*f^2-r^3 by unfold w delta nm; simp; ring]
  have nz : φ w ≠ 0 := by
    intro hh
    rw [hh,span_singleton_eq_bot.mpr rfl,absNorm_bot] at H
    omega
  apply lowElim φ hi h _ threePrime (residue φ hi hs hd h _ threePrime h3).1
    ((vanish_base φ _ h3 _).mpr dvd_rfl) (baseNorm φ hi hs hd _) (φ w) _ nz
    (by
      rw [H,show (3:G).norm.natAbs=9 by decide]
      have h9 : (gpMap φ 3)^2 = gpMap φ 9 := by rw [← map_pow,show (3:G)^2=9 by decide]
      rw [h9]
      exact hn.2)
  have hr' : (3:G) ∣ e*f^2-r^3 := by simpa using (mult _ _).mpr hr
  let u : Cb e f := ⟨0,1,0⟩
  have hw : w=u-base e f r := by
    change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
    apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
  have hp3 : base e f 3 ∣ u^3-(base e f r)^3 := by
    rw [cubeU,← map_pow,← map_sub]
    exact map_dvd _ hr'
  rw [← map_pow,hw]
  apply map_dvd φ
  convert dvd_add hp3 (dvd_mul_right (base e f 3) (u*base e f r^2-u^2*base e f r)) using 1
  rw [map_ofNat (base e f)]
  ring

lemma avoidEF (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (sqf : Squarefree (e*f)) : ¬ p ∣ e*f := by
  have aux (a b : G) (t : Cb e f) (ht : t^3=base e f (a*b^2))
      (hsq : Squarefree (a*b)) (ha : p ∣ a) : False := by
    obtain ⟨c,rfl⟩ := ha
    have hn : ¬p ∣ c*b := by
      intro hx
      obtain ⟨d,hd'⟩ := hx
      exact hp.not_isUnit (hsq p ⟨d, by rw [mul_assoc,hd',← mul_assoc]⟩)
    have hn' : ¬p ∣ c*b^2 := by
      rw [sq,← mul_assoc,hp.dvd_mul]
      exact fun h => h.elim hn (fun h => hn (dvd_mul_of_dvd_right h _))
    exact ramElim φ hi hs hd h p hp hb (φ t) (gpMap φ (c*b^2))
      (by rw [← map_pow,ht,← map_mul,← mul_assoc]; rfl)
      (fun H => hn' ((vanish_base φ _ hb _).mp H))
  rw [hp.dvd_mul]
  exact fun h => h.elim (aux e f _ (cubeU e f) sqf)
    (aux f e _ (cubeV e f) (mul_comm e f ▸ sqf))
end Cb
namespace Cb
open Ideal
def meets (e f p : G) (l : List Entry) :=
  ∀ (L : Type) [Field L] [Finite L] (F : G →+* L) (u : L), (∀ z, F z = 0 ↔ p ∣ z) →
    Nat.card L=p.norm.natAbs → u^3=F (e*f^2) →
    ∃ t ∈ l, t.1.1=p ∧ F t.1.2 = u

variable {K : Type} [Field K] [NumberField K] [Cut K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

omit [NumberField K] [Cut K] in
include hs in
lemma identify (p r : G) (hb : span {p}=comap (gpMap φ) P)
    (hc : IsCoprime p (3*f)) (ht : φ (delta e f r) ∈ P) :
    col φ (p,r) = P := by
  let B := gpMap φ
  let I := col φ (p,r)
  have H : I ≤ P := sup_le ((span_singleton_le_iff_mem _).mpr
    ((vanish_base φ p hb _).mpr dvd_rfl)) ((span_singleton_le_iff_mem _).mpr ht)
  apply le_antisymm H
  intro y hy
  obtain ⟨w,hw⟩ := hs y
  let q := f*(w.x+w.y*r)+w.z*r^2
  let t : Cb e f := ⟨f*w.y+w.z*r,w.z,0⟩
  have hE : B (3*f)*y = B q + φ (delta e f r)*φ t := by
    rw [map_mul,map_ofNat,mul_comm (3:𝓞 K),mul_assoc,← hw]
    change φ (base e f f)*φ w = _ + _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    rfl
  have hm : φ (delta e f r)*φ t ∈ I := Ideal.mul_mem_right _ _ (secondI _ _)
  have hpq : p ∣ q := (vanish_base φ p hb _).mp (show B q ∈ P by
    rw [← add_sub_cancel_right (B q) (φ (delta e f r)*φ t),← hE]
    exact P.sub_mem (P.mul_mem_left _ hy) (H hm))
  have hq : B q ∈ I := Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd B hpq))
  have hh : B (3*f)*y ∈ I := hE.symm ▸ I.add_mem hq hm
  obtain ⟨u,v,hc'⟩ := hc.map B
  rw [← one_mul y,← hc',add_mul,mul_right_comm u,mul_assoc v]
  exact I.add_mem (I.mul_mem_left _ (firstI _ _)) (I.mul_mem_left _ hh)

include hi hs hd
lemma elimPrime (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (l : List Entry) (hc : IsCoprime p (3*f)) (all : ∀ t ∈ l, cl (col φ t.1)=0)
    (hL : meets e f p l) : False := by
  have HM := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  let _ := Ideal.Quotient.field P
  let F := (Ideal.Quotient.mk P).comp (gpMap φ)
  let u := (⟨0,1,0⟩ : Cb e f)
  let U := Ideal.Quotient.mk P (φ u)
  have H : U^3=F (e*f^2) := by
    unfold U u
    rw [← map_pow,← map_pow,cubeU]
    rfl
  have hz (z : G) : F z=0 ↔ p ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans (vanish_base φ p hb z)
  obtain ⟨⟨⟨q,r⟩,v⟩,ht,hq,hr⟩ := hL _ F U hz
    (by rw [← Ideal.absNorm_eq_natCard]; exact (residue φ hi hs hd h p hp hb).1) H
  change q=p at hq
  subst q
  have hδ : φ (delta e f r) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have he : delta e f r=u-base e f r := by
      change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
      apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
    rw [he,map_sub,map_sub,sub_eq_zero]
    exact hr.symm
  exact h.nz (by rw [← identify φ hs _ _ hb hc hδ];exact all ((p,r),v) ht)

end Cb
namespace Cb
def dnOne : D := ⟨1,0,0,0⟩
def redD (q : ℕ) (d : D) : D := ⟨d.a % q,d.b % q,d.c % q,d.d % q⟩
def powD (q : ℕ) (d : D) : ℕ → ℕ → D
  | 0,_ => dnOne
  | k+1,n => let y := powD q d k (n/2)
             redD q (if n % 2 = 0 then tm y y else tm (tm y y) d)
def modExp (q x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,n => let y := modExp q x k (n/2)
             (if n % 2 = 0 then y*y else y*y*x) % q
def noRoot (p d : D) (v : ℕ) : Bool :=
  let q := dn p
  q == 3*(q/3)+1 && decide (q/3 < 32768) &&
    if v == 0 then !divD p (mi (powD q d 15 (q/3)) dnOne)
    else divD p (mi d ⟨v,0,0,0⟩) && !divD p (mi ⟨modExp q v 15 (q/3),0,0,0⟩ dnOne)
def listed (p : D) (t : ℕ) : Bool := sameD p (pole t)
def point (m d : D) (B : ℕ) (l : Deck) (h v : ℕ) : Bool :=
  let p := pole h
  let q := dn p
  decide (B < q) ||
    if v == 0 then divD p m
    else if v % 2 == 0 then noRoot p d (v/2-1)
    else
      let u := slot l (v/2 % 8192)
      let a := zeroD u
      listed p u &&
        if v/16384 == 0 then q == 3*(q/3)+2 && divD p (mi (cubD a) d)
        else
          let w := slot l (v/16384 % 8192)
          let t := slot l (v/134217728)
          let b := zeroD w
          let c := zeroD t
          listed p w && listed p t && divD p (pl (pl a b) c) &&
            divD p (pl (pl (tm a b) (tm b c)) (tm c a)) && divD p (mi (tm (tm a b) c) d)
def marchP (m d : D) (B : ℕ) (l : Deck) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | h::hs,v::vs => point m d B l h v && marchP m d B l hs vs
def Trail (e f : G) (l : Deck) (ps : List ℕ) : Prop :=
  ∀ h ∈ ps, ∃ v, point (enc (3*e*f)) (enc (e*f^2)) (7*(e*f).norm.natAbs) l h v = true
lemma trail {e f : G} {l : Deck} {ps : List ℕ} (vs : List ℕ)
    (h : marchP (enc (3*e*f)) (enc (e*f^2)) (7*(e*f).norm.natAbs) l ps vs) : Trail e f l ps := by
  induction ps generalizing vs with
  | nil => simp [Trail]
  | cons p ps ih =>
    cases vs with
    | nil => simp [marchP] at h
    | cons v vs =>
      rw [marchP,Bool.and_eq_true] at h
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨v,h.1⟩
      · exact ih _ h.2 _ hw
lemma Trail.join {e f : G} {l : Deck} {ps qs : List ℕ} (h : Trail e f l ps) (k : Trail e f l qs) :
    Trail e f l (ps++qs) := fun w hw => (List.mem_append.mp hw).elim (h w) (k w)
end Cb
namespace Cb
section
variable {L : Type} [Field L] (F : G →+* L) (q : ℕ)
lemma remNat (hz : (q:L)=0) (x : ℕ) : ((x % q:ℕ):L) = x := by
  have h := congrArg (fun a : ℕ => (a:L)) (Nat.mod_add_div x q)
  simpa [hz] using h
lemma remD (hz : (q:L)=0) (d : D) : F (redD q d).g=F d.g := by
  have val (x : D) : F x.g = ((x.a:L)-x.b)+((x.c:L)-x.d)*F J := by
    have h : x.g = ((x.a:G)-x.b)+((x.c:G)-x.d)*J := by
      apply Zsqrtd.ext <;> simp [D.g,J]
    rw [h,map_add,map_mul,map_sub,map_sub,map_natCast,map_natCast,map_natCast,map_natCast]
  rw [val,val]
  simp only [redD,remNat q hz]

lemma powerD (hz : (q:L)=0) (d : D) (k n : ℕ) (h : n<2^k) :
    F (powD q d k n).g = F d.g ^ n := by
  induction k generalizing n with
  | zero =>
    rw [powD,show n=0 by simp at h;omega,pow_zero,show dnOne.g=1 from rfl,map_one]
  | succ k ih =>
    rw [pow_succ] at h
    rw [powD,remD F q hz]
    split
    next hh =>
      rw [tm_g,map_mul,ih _ (by omega),← pow_add]
      congr 1;omega
    next hh =>
      rw [tm_g,tm_g,map_mul,map_mul,ih _ (by omega),← pow_add,← pow_succ]
      congr 1;omega

lemma powerN (hz : (q:L)=0) (d k n : ℕ) (h : n<2^k) :
    (modExp q d k n:L) = (d:L)^n := by
  induction k generalizing n with
  | zero => rw [modExp,show n=0 by simp at h;omega,pow_zero,Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    rw [modExp,remNat q hz]
    split
    · rw [Nat.cast_mul,ih _ (by omega),← pow_add]
      congr 1;omega
    · rw [Nat.cast_mul,Nat.cast_mul,ih _ (by omega),← pow_add,← pow_succ]
      congr 1;omega
end

lemma dvIFF {L : Type} [Field L] (F : G →+* L) (p : D) (hp : p.g ≠ 0)
    (hz : ∀ z, F z=0 ↔ p.g ∣ z) (w : D) : divD p w = true ↔ F w.g=0 :=
  by rw [div_g,hz];exact ⟨dvd_of _ _ hp,dv_true⟩

lemma noHit {L : Type} [Field L] (F : G →+* L) (p d : D) (hp : p.g ≠ 0)
    (hz : ∀ z, F z=0 ↔ p.g ∣ z) (hq : (↑(dn p):L)=0) (v : ℕ)
    (he : ∀ u : L, u^3=F d.g → u^(dn p-1)=1)
    (u : L) (hu : u^3=F d.g) (h : noRoot p d v) : False := by
  simp only [noRoot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have ht := he u hu
  rw [show dn p-1=3*(dn p/3) by omega,pow_mul,hu] at ht
  have h4 : dn p/3 < 2^15 := h2
  have hn (n : ℕ) : F (⟨n,0,0,0⟩:D).g=n := by
    rw [show (⟨n,0,0,0⟩:D).g=(n:G) by apply Zsqrtd.ext <;> simp [D.g],map_natCast]
  split at h3
  · rw [Bool.not_eq_true'] at h3
    apply Bool.noConfusion (h3.symm.trans ((dvIFF F p hp hz _).mpr ?_))
    rw [mi_g,map_sub,powerD F _ hq _ _ _ h4,ht,show dnOne.g=1 from rfl,map_one,sub_self]
  · rw [Bool.and_eq_true,Bool.not_eq_true'] at h3
    have hv := (dvIFF F p hp hz _).mp h3.1
    rw [mi_g,map_sub,hn,sub_eq_zero] at hv
    apply Bool.noConfusion (h3.2.symm.trans ((dvIFF F p hp hz _).mpr ?_))
    rw [mi_g,map_sub,hn,powerN _ hq _ _ _ h4,← hv,ht,show dnOne.g=1 from rfl,map_one,sub_self]
end Cb
namespace Cb
set_option maxHeartbeats 1300000 in
lemma atPoint {e f : G} (l : Deck) (h v : ℕ) (hp : Prime (pole h).g)
    (hN : (pole h).g.norm.natAbs ≤ 7*(e*f).norm.natAbs) (hg : ¬(pole h).g ∣ 3*e*f)
    (hv : point (enc (3*e*f)) (enc (e*f^2)) (7*(e*f).norm.natAbs) l h v) :
    meets e f (pole h).g (entries l) := by
  intro L _ _ F u hz hq hu
  let _ := Fintype.ofFinite L
  let p := pole h
  let d := enc (e*f^2)
  have ef : F d.g ≠ 0 := by
    rw [show d.g=e*f^2 from enc_g _,Ne,hz]
    intro he
    apply hg
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    exact hp.dvd_mul.mpr ((hp.dvd_mul.mp he).imp_right (fun ht => hp.dvd_of_dvd_pow ht))
  have he (w : L) (hw : w^3=F d.g) : w^(dn p-1)=1 := by
    rw [dn_g,← hq,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (by intro ht;rw [ht] at hw;simp [← hw] at ef)
  have hu' : u^3=F d.g := by rw [show d.g=e*f^2 from enc_g _,hu]
  have hd := dvIFF F (pole h) hp.ne_zero hz
  have get (j : ℕ) (ht : listed p (slot l j))
      (hr : F (zeroD (slot l j)).g = u) :
      ∃ t ∈ entries l, t.1.1=p.g ∧ F t.1.2=u := by
    have hh : (readAt l j).1.1=p.g := (same_g ht).symm
    refine ⟨readAt l j,?_,hh,hr⟩
    apply (grab_ok l j).resolve_left
    intro h0
    rw [h0] at hh
    exact hp.not_isUnit (hh ▸ isUnit_one)
  unfold point at hv
  dsimp only at hv
  rw [Bool.or_eq_true,decide_eq_true_eq,dn_g] at hv
  replace hv := hv.resolve_left hN.not_gt
  split at hv
  · rw [div_g,enc_g] at hv
    exact (hg (dvd_of _ _ hp.ne_zero hv)).elim
  · split at hv
    · have hq0 : (↑(dn p):L)=0 := by
        rw [dn_g,← hq,Nat.card_eq_fintype_card]
        exact FiniteField.cast_card_eq_zero L
      exact (noHit F p d hp.ne_zero hz hq0 _ he u hu' hv).elim
    rw [Bool.and_eq_true] at hv
    obtain ⟨h1,hv⟩ := hv
    split at hv
    · rw [Bool.and_eq_true,beq_iff_eq,hd,mi_g,cub_g,map_sub,map_pow,sub_eq_zero] at hv
      have eq (w : L) (hw : w^3=F d.g) : w=(F d.g)^(2*(dn p/3)+1) := by
        have h2 : dn p=3*(dn p/3)+2 := by rw [dn_g];exact hv.1
        rw [← hw,← pow_mul,show 3*(2*(dn p/3)+1)=(dn p-1)*2+1 by omega,
          pow_succ,pow_mul,he w hw,one_pow,one_mul]
      exact get _ h1 ((eq _ hv.2).trans (eq u hu').symm)
    · simp only [Bool.and_eq_true,hd,pl_g,tm_g,mi_g,map_sub,map_mul,map_add,sub_eq_zero] at hv
      obtain ⟨⟨⟨⟨h2,h3⟩,hs⟩,ht⟩,hw⟩ := hv
      let a := F (zeroD (slot l (v/2 % 8192))).g
      let b := F (zeroD (slot l (v/16384 % 8192))).g
      let c := F (zeroD (slot l (v/134217728))).g
      have ha : a+b+c=0 := hs
      have hb : a*b+b*c+c*a=0 := ht
      have hc : a*b*c=F d.g := hw
      have H : (u-a)*(u-b)*(u-c)=0 := by
        linear_combination hu' - u^2*ha + u*hb - hc
      simp only [mul_eq_zero,sub_eq_zero] at H
      rcases H with (r|r)|r
      · exact get _ h1 r.symm
      · exact get _ h2 r.symm
      · exact get _ h3 r.symm
end Cb
namespace Cb
def keep (h : ℕ) : Bool :=
  let p := pole h
  let q := dn p
  decide (1 < q ∧ q ≤ 58534) &&
    (q == q.minFac || (q.minFac % 4 == 3 && divD p ⟨q.minFac,0,0,0⟩))
def fullGrid : List ℕ := (List.range 242).flatMap fun a =>
  ((List.range 242).map fun b => a+256*b).filter fun h => decide (0 < h % 256) && keep h
end Cb
namespace Cb
lemma dvIff {p z : G} (hp : p ≠ 0) : dv p z = true ↔ p ∣ z := by
  refine ⟨dvd_of p z hp,fun h => ?_⟩
  have ht := (mult p.norm (z*star p)).mp (by
    rw [Zsqrtd.norm_eq_mul_conj]; exact mul_dvd_mul h dvd_rfl)
  exact decide_eq_true ht

open Ideal
set_option maxHeartbeats 1000000 in
lemma findRoot {e f p : G} (hp : Prime p)  (hn : p.norm.natAbs ≤ 7*(e*f).norm.natAbs)
    (h : ¬p ∣ 3*e*f) (l : Deck) (hMax : 7*(e*f).norm.natAbs ≤ 58534)
    (test : Trail e f l fullGrid)
    (hu0 : 0 < p.re) (hv0 : 0 ≤ p.im) : meets e f p (entries l) := by
  intro L _ _ F u hz hq hu
  let _ := Fintype.ofFinite L
  obtain ⟨m,hm,k,hp',hk⟩ := FiniteField.card' L
  rw [Nat.card_eq_fintype_card,hk] at hq
  have hm' : p.norm.natAbs.minFac=m := by
    rw [← hq]
    have ht : 1 < m^(k:ℕ) := one_lt_pow₀ hp'.one_lt k.ne_zero
    have hmin := Nat.minFac_prime ht.ne'
    exact (Nat.prime_dvd_prime_iff_eq hmin hp').mp (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hh : 1 < p.norm.natAbs := hq ▸ one_lt_pow₀ hp'.one_lt k.ne_zero
  have hd : dv p (p.norm.natAbs.minFac:G)=true :=
    (dvIff hp.ne_zero).mpr ((hz _).mp (by rw [hm',map_natCast,CharP.cast_eq_zero L m]))
  have sk : ¬ (p.norm.natAbs ≠ p.norm.natAbs.minFac ∧ p.norm.natAbs.minFac % 4 ≠ 3) := by
    rw [hm']
    rintro ⟨he,hh'⟩
    have h2 : m^2 ≤ p.norm.natAbs := by
      have hk' : 2 ≤ (k:ℕ) := by
        have ht := k.pos
        by_contra! he'
        rw [show (k:ℕ)=1 by omega,pow_one] at hq
        exact he hq.symm
      exact (Nat.pow_le_pow_right hp'.pos hk').trans hq.le
    have hy := (dvIff hp.ne_zero).mp hd
    rw [hm'] at hy
    obtain ⟨y,hy⟩ := hy
    have hm0 : ((m:G).norm).natAbs=m^2 := by simp [Zsqrtd.norm_natCast,Int.natAbs_mul,sq]
    have hx := (Nat.cast_ne_zero.mpr hp'.ne_zero : (m:G) ≠ 0)
    rw [hy] at hx hm0
    rw [Zsqrtd.norm_mul,Int.natAbs_mul] at hm0
    have hpos := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr (right_ne_zero_of_mul hx))
    have hu : IsUnit y := Zsqrtd.norm_eq_one_iff.mp (by nlinarith)
    have : Fact m.Prime := ⟨hp'⟩
    apply hh'
    rw [← GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime m,hy]
    obtain ⟨w,rfl⟩ := hu
    exact (Associated.prime (show Associated p (p*w.val) from ⟨w,rfl⟩)) hp
  have hsum := hn.trans hMax
  rw [normxy] at hsum
  have small (k : ℕ) (hh : k^2 ≤ 58534) : k < 242 := by nlinarith
  have ha := small p.re.natAbs (by omega)
  have hb := small p.im.natAbs (by omega)
  let t := p.re.natAbs+256*p.im.natAbs
  have hx : t % 256 = p.re.natAbs := by dsimp [t];omega
  have hy : t/256 % 256 = p.im.natAbs := by dsimp [t];omega
  have eq : (pole t).g=p := by
    apply Zsqrtd.ext <;> simp [pole,D.g,hx,hy,abs_of_pos hu0,abs_of_nonneg hv0]
  have hs : t ∈ fullGrid := by
    rw [fullGrid,List.mem_flatMap]
    refine ⟨p.re.natAbs,List.mem_range.mpr ha,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨p.im.natAbs,List.mem_range.mpr hb,rfl⟩
    · simp only [keep,div_g,dn_g,eq,hx,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
      refine ⟨by omega,⟨hh,hn.trans hMax⟩,?_⟩
      by_cases hm0 : p.norm.natAbs=p.norm.natAbs.minFac
      · exact .inl hm0
      · refine .inr ⟨Classical.byContradiction fun hn0 => sk ⟨hm0,hn0⟩,?_⟩
        have hcast (n : ℕ) : (⟨n,0,0,0⟩:D).g=(n:G) := by apply Zsqrtd.ext <;> simp [D.g]
        rw [hcast];exact hd
  obtain ⟨v,hv⟩ := test _ hs
  have H := atPoint (e:=e) (f:=f) l t v (by rw [eq];exact hp) (by rw [eq];exact hn) (by rw [eq];exact h) hv
  rw [eq] at H
  exact H L F u hz (by rw [Nat.card_eq_fintype_card,hk,hq]) hu

end Cb
namespace Cb
open Ideal
lemma quadrant (p : G) (h : p ≠ 0) :
    ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
  have aux (x : G) (hx : IsUnit x) (h1 : 0 < (p*x).re) (h2 : 0 ≤ (p*x).im) :
      ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
    obtain ⟨u,rfl⟩ := hx
    exact ⟨_,span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩),h1,h2⟩
  have h0 : p.re ≠ 0 ∨ p.im ≠ 0 := not_and_or.mp (fun hz => h (Zsqrtd.ext hz.1 hz.2))
  have hj : IsUnit J := isUnit_iff_exists_inv.mpr ⟨-J,by decide⟩
  by_cases h1 : 0 < p.re ∧ 0 ≤ p.im
  · exact ⟨_,rfl,h1⟩
  by_cases h2 : p.re < 0 ∧ p.im ≤ 0
  · exact aux (-1) isUnit_one.neg (by simp;omega) (by simp;omega)
  by_cases h3 : 0 < p.im ∧ p.re ≤ 0
  · exact aux (-J) hj.neg (by simp [J];omega) (by simp [J];omega)
  exact aux J hj (by simp [J];omega) (by simp [J];omega)

set_option maxHeartbeats 1000000 in
lemma cover {e f : G} (sqf : Squarefree (e*f)) (r : G)
    (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs)
    (hn' : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81)
    (l : Deck) (hm : 7*(e*f).norm.natAbs ≤ 58534)
    (test : Trail e f l fullGrid)
    (loose : Bool) (hw : loose = true → width f = 5)
    (extra : ∀ (K : Type) [Field K] [NumberField K] [Cut K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → (∀ s ∈ entries l, cl (col φ s.1)=0) →
      (3:G) ∣ e*f ∨ (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨ cl (col φ (9,r))=0)
    (killAll : ∀ (K : Type) [Field K] [NumberField K] [Cut K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → (loose = true → cl (col φ (readAt l 1).1)=0) → ∀ s ∈ entries l, cl (col φ s.1)=0) : Short e f := by
  intro K _ _ φ hd hi hs
  refine ⟨if loose then col φ (readAt l 1).1 else span {1},?_,?_⟩
  · intro h0
    split
    next he => exact (show (1:ℕ) ≠ 5 by decide) (h0.symm.trans (hw he)) |>.elim
    next => exact fullOne _
  intro _ ht P _ hN
  have kill := killAll K φ hi (by intro he;rw [ite_eq_left he] at ht;exact ht)
  by_contra h
  obtain ⟨Q,hQ,hB⟩ := least h
  obtain ⟨p,hp,he⟩ := below φ hQ
  obtain ⟨q,hq,hu,hv⟩ := quadrant p hp.ne_zero
  have hnq : q ≠ 0 := by intro hz; rw [hz] at hu;exact lt_irrefl 0 hu
  have hpr := (span_singleton_prime hnq).mp (by rw [hq];exact (span_singleton_prime hp.ne_zero).mpr hp)
  have eq := hq.trans he
  have H : ¬ q ∣ 3 := by
    intro ht0
    exact avoidThree φ hi hs hd hQ q hpr eq r hr ⟨hn,by
    rcases extra K φ hi kill with hh|hh|hh
    · exact (avoidEF φ hi hs hd hQ q hpr eq sqf (dvd_trans ht0 hh)).elim
    · exact .inl hh
    · exact .inr ⟨by omega,hh⟩⟩ ht0
  have H' := avoidEF φ hi hs hd hQ q hpr eq sqf
  have hn : ¬ q ∣ 3*e*f := by rw [mul_assoc,hpr.dvd_mul];exact not_or.mpr ⟨H,H'⟩
  have hc : IsCoprime q (3*f) := hpr.coprime_iff_not_dvd.mpr
    (fun ht => hn (by rw [mul_right_comm];exact dvd_mul_of_dvd_left ht _))
  have hqN := (residue φ hi hs hd hQ q hpr eq).1.symm.le.trans (hB.trans hN)
  apply elimPrime φ hi hs hd hQ q hpr eq (entries l) hc kill
  exact findRoot hpr hqN hn l hm test hu hv
end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K] [Cut K]

lemma clAt (d : Deck) (φ : Cb e f →+* 𝓞 K) (h : ∀ s ∈ entries d, cl (col φ s.1)=0)
    (k : ℕ) : cl (col φ (readAt d k).1)=0 := by
  rcases grab_ok d k with he|he
  · rw [he]
    simpa [sound] using empty_ok φ 0 0
  · exact h _ he

lemma divCert0 {x y : G} (h : x ≠ 0 ∧ dv x y) : x ∣ y := dvd_of _ _ h.1 h.2

lemma extra3 (d : Deck) (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (h : ∀ s ∈ entries d, cl (col φ s.1)=0)
    (r : G) (x : Cb e f) (i j k : ℕ)
    (hh : row x [(9,r),(readAt d i).1,(readAt d j).1,(readAt d k).1]) :
    cl (col φ (9,r))=0 := by
  have ht := relation φ hi _ _ hh
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,clAt d φ h,add_zero] using ht

def Heads (d : Deck) (t : ℕ) (e f : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Cut K] (φ : Cb e f →+* 𝓞 K),
    Function.Injective φ → ∀ i, 3 ≤ i → i < t →
      (readAt d i).2 = (0,0) ∧ cl (col φ (readAt d i).1) = 0

lemma noHeads (d : Deck) (e f : G) : Heads d 3 e f := by
  intro K _ _ _ φ hi i h1 h2
  omega

lemma extraHeads {e f : G} (d a : Deck) (x y : ℕ × ℕ)
    (r : matrixOK e f a x y false) (w : Walk e f a 3 (a.2+1))
    (h : (readAt d 3).2=(0,0) ∧ (readAt d 4).2=(0,0) ∧
      (readAt d 3).1=(readAt a 1).1 ∧ (readAt d 4).1=(readAt a 2).1) :
    Heads d 5 e f := by
  intro K _ _ _ φ hi i hi1 hi2
  have hh := kill φ hi a _ w x y false r (by simp) (noHeads _ _ _ _ φ hi)
  interval_cases i
  · exact ⟨h.1,by rw [h.2.2.1];exact clAt a φ hh 1⟩
  · exact ⟨h.2.1,by rw [h.2.2.2];exact clAt a φ hh 2⟩

lemma checkedClass (e f r : G) (d : Deck) (t : ℕ) (a b : ℕ × ℕ) (loose : Bool)
    (sq : Squarefree (e*f)) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs) (hm : 7*(e*f).norm.natAbs ≤ 58534)
    (hw : loose = true → width f = 5)
    (q : matrixOK e f d a b loose) (hs : Walk e f d t (d.2+1)) (ht : Trail e f d fullGrid)
    (init : Heads d t e f)
    (hh : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81 ∧
      ((3:G) ∣ e*f ∨ ∃ (x : Cb e f) (i j k : ℕ), row x [(9,r),(readAt d i).1,(readAt d j).1,(readAt d k).1])) :
    Short e f := by
  apply cover sq r hr hn (hh.imp_right And.left) d hm ht loose hw _
    (fun K _ _ _ φ hi hz => kill φ hi d t hs a b loose q hz (init K φ hi))
  intro K _ _ _ φ hi h
  rcases hh with h0|⟨_,h0|⟨x,i,j,k,hx⟩⟩
  · exact .inr (.inl h0)
  · exact .inl h0
  · exact .inr (.inr (extra3 d φ hi h r x i j k hx))
end Cb
end ST
