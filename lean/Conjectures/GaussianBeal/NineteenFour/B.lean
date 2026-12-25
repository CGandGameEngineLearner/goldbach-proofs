import Conjectures.GaussianBeal.NineteenFour.A

namespace G19
open NumberField
open NumberField.Units


namespace Cb
variable {e f : G}

def Global (c k : G) (alt : Option (Cb e f)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : Cb e f →+* 𝓞 K),
    Setup φ ∧ ∀ a b : G, IsCoprime a c → IsCoprime b c → a^3+b^5=c^19 →
    PrincipalStep φ a k 1 1 ∨ ∃ W ∈ alt, PrincipalStep φ a k 3 W

lemma finish (c k : G) (alt : Option (Cb e f)) (U T : Cb e f)
    (g : Global c k alt) (un : (nm U).norm = 1 ∧ (nm T).norm = 1)
    (s : separate U T) (hc : c.norm.natAbs ≤ 872)
    (h : ¬ Escape c k 3 1 U T) (ht : ∀ W ∈ alt, ¬ Escape c k 9 W U T) : ¬ bad c := by
  obtain ⟨K,_,_,φ,S,step⟩ := g
  rintro ⟨a,b,_,hb,ha,hbc,he⟩
  rcases step a b ha hbc he with hp|⟨W,hw,hp⟩
  · exact h (by simpa using bridge φ S U T un s a b c k 1 1 ha he hb hc hp)
  · exact ht W hw (by simpa only [show (3:G)*3=9 by decide] using bridge φ S U T un s a b c k 3 W ha he hb hc hp)

end Cb


namespace Cb

def F0 := Global (e:=⟨-9,4⟩) (f:=⟨1,0⟩) ⟨26,10⟩ (⟨26,10⟩^6*⟨1,-1⟩) none
lemma end0 (g : F0) : ¬ bad ⟨26,10⟩ :=
  finish _ _ _ _ _ g units0 sep0 (by decide) elim0 (by simp)
def F1 := Global (e:=⟨-7,7⟩) (f:=⟨1,0⟩) ⟨28,0⟩ (⟨28,0⟩^6*⟨1,-1⟩) (some ⟨⟨0,-3267⟩,⟨-1080,-1080⟩,⟨-702,0⟩⟩)
lemma end1 (g : F1) : ¬ bad ⟨28,0⟩ :=
  finish _ _ _ _ _ g units1 sep1 (by decide) elim1 (by simp only [Option.mem_some_iff]; rintro W rfl; exact elim1t)
def F2 := Global (e:=⟨0,-5⟩) (f:=⟨1,-1⟩) ⟨20,20⟩ (⟨20,20⟩^6*⟨1,-1⟩) (some ⟨⟨0,-297⟩,⟨0,-108⟩,⟨27,27⟩⟩)
lemma end2 (g : F2) : ¬ bad ⟨20,20⟩ :=
  finish _ _ _ _ _ g units2 sep2 (by decide) elim2 (by simp only [Option.mem_some_iff]; rintro W rfl; exact elim2t)
def F3 := Global (e:=⟨-1,0⟩) (f:=⟨3,-1⟩) ⟨28,4⟩ (⟨28,4⟩^6*⟨1,-1⟩) none
lemma end3 (g : F3) : ¬ bad ⟨28,4⟩ :=
  finish _ _ _ _ _ g units3 sep3 (by decide) elim3 (by simp)
def F4 := Global (e:=⟨-10,1⟩) (f:=⟨1,0⟩) ⟨22,18⟩ (⟨22,18⟩^6*⟨1,-1⟩) none
lemma end4 (g : F4) : ¬ bad ⟨22,18⟩ :=
  finish _ _ _ _ _ g units4 sep4 (by decide) elim4 (by simp)
def F5 := Global (e:=⟨-6,13⟩) (f:=⟨1,-1⟩) ⟨26,12⟩ (⟨26,12⟩^6*⟨1,0⟩) none
lemma end5 (g : F5) : ¬ bad ⟨26,12⟩ :=
  finish _ _ _ _ _ g units5 sep5 (by decide) elim5 (by simp)
def F6 := Global (e:=⟨-3,14⟩) (f:=⟨1,-1⟩) ⟨28,6⟩ (⟨28,6⟩^6*⟨1,0⟩) none
lemma end6 (g : F6) : ¬ bad ⟨28,6⟩ :=
  finish _ _ _ _ _ g units6 sep6 (by decide) elim6 (by simp)
def F7 := Global (e:=⟨2,-3⟩) (f:=⟨1,0⟩) ⟨24,16⟩ (⟨24,16⟩^6*⟨0,-2⟩) none
lemma end7 (g : F7) : ¬ bad ⟨24,16⟩ :=
  finish _ _ _ _ _ g units7 sep7 (by decide) elim7 (by simp)
def F8 := Global (e:=⟨-9,5⟩) (f:=⟨1,0⟩) ⟨28,8⟩ (⟨28,8⟩^6*⟨1,-1⟩) none
lemma end8 (g : F8) : ¬ bad ⟨28,8⟩ :=
  finish _ _ _ _ _ g units8 sep8 (by decide) elim8 (by simp)
def F9 := Global (e:=⟨-10,3⟩) (f:=⟨1,0⟩) ⟨26,14⟩ (⟨26,14⟩^6*⟨1,-1⟩) none
lemma end9 (g : F9) : ¬ bad ⟨26,14⟩ :=
  finish _ _ _ _ _ g units9 sep9 (by decide) elim9 (by simp)

set_option maxHeartbeats 1500000 in
theorem reduction
    (g0 : F0) (g1 : F1) (g2 : F2) (g3 : F3) (g4 : F4)
    (g5 : F5) (g6 : F6) (g7 : F7) (g8 : F8) (g9 : F9) : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([776, 784, 800, 808, 820, 832, 848, 872] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c N _ hB _ _ ha hb hc hs he
  obtain ⟨z,hz,hbad⟩ := reduce c hc ⟨a,b,hB,hs,ha,hb,he⟩
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact end0 g0 hbad
  · exact end1 g1 hbad
  · exact end2 g2 hbad
  · exact end3 g3 hbad
  · exact end4 g4 hbad
  · exact end5 g5 hbad
  · exact end6 g6 hbad
  · exact end7 g7 hbad
  · exact end8 g8 hbad
  · exact end9 g9 hbad
end Cb

namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]

lemma fifthIdeal {R : Type} [CommRing R] [IsDedekindDomain R]
    (x y b : R) (h : x*y=b^5) (hc : IsCoprime x y) :
    ∃ I : Ideal R, I^5=Ideal.span {x} := by
  have hu : IsUnit (gcd (Ideal.span {x}) (Ideal.span {y})) := by
    rw [Ideal.isUnit_iff,Ideal.gcd_eq_sup,← Ideal.isCoprime_iff_sup_eq,
      Ideal.isCoprime_span_singleton_iff]
    exact hc
  have he : Ideal.span {x} * Ideal.span {y} = Ideal.span {b} ^ 5 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,h]
  obtain ⟨I,hI⟩ := exists_eq_pow_of_mul_eq_pow hu he
  exact ⟨I,hI.symm⟩

lemma adjObj (e f a k : G) :
    adj (obj e f a k) = base e f (3*a^2) + obj e f a k * (obj e f a k - base e f (3*a)) := by
  have q (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [adj,obj,q,sub_eq_add_neg,opp,plus,times] <;> ring

lemma ordinary (φ : Cb e f →+* 𝓞 K) (a b c h : G)
    (hc : c = e*f^2*h^3) (ha : IsCoprime a c) (hb : IsCoprime b 3)
    (he : a^3+b^5=c^19) : PrincipalStep φ a (c^6*h) 1 1 := by
  let A := obj e f a (c^6*h)
  let B := base e f
  have H : A*adj A = (B (-b))^5 := by
    rw [adj_id,← map_pow,show (-b)^5= -(b^5) by ring,← factor a b c h hc he]
    rfl
  have ab : IsCoprime a b := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 5)).mp
    have ht : IsCoprime a (c^19) := ha.pow_right
    rw [← he,add_comm,show a^3=a*a^2 by ring] at ht
    exact ht.of_add_mul_left_right
  have aux (x : G) (hx : IsCoprime b x) : IsCoprime A (B x) := by
    have ht : IsCoprime ((B (-b))^5) (B x) := (hx.neg_left.map B).pow_left
    rw [← H] at ht
    exact ht.of_mul_left_left
  have hco : IsCoprime A (adj A) := by
    rw [show adj A = B (3*a^2) + A * (A - B (3*a)) from adjObj _ _ _ _]
    exact (aux _ (hb.symm.mul_left ab.pow_left).symm).add_mul_left_right _
  obtain ⟨I,hI⟩ := fifthIdeal (φ A) (φ (adj A)) (φ (B (-b)))
    (by rw [← map_mul,H,map_pow]) (hco.map φ)
  exact ⟨φ A,I,by simp [A],hI⟩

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

open Polynomial in
lemma cubicDiv (C x y z : 𝓞 K) (h : C*(C^2-3*x*C+9*y) = 27*z) :
    ∃ Z : 𝓞 K, C = 3*Z := by
  let i := algebraMap (𝓞 K) K
  let P : Polynomial (𝓞 K) :=
    X^3 + (Polynomial.C (-x)*X^2 + Polynomial.C y*X^1 + Polynomial.C (-z))
  have hm : P.Monic := by
    apply monic_X_pow_add
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide)))
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by decide))
      (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by decide)))
  have hi : IsIntegral (𝓞 K) (i C / 3) := by
    refine ⟨P,hm,?_⟩
    have h' := congrArg i h
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat] at h'
    change aeval (i C/3) P = 0
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C,map_neg,pow_one]
    change (i C/3)^3 + (-i x*(i C/3)^2 + i y*(i C/3) + -i z) = 0
    linear_combination h'/27
  obtain ⟨Z,hZ⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨Z,?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_ofNat,hZ]
  field_simp
  rfl

lemma coprimeAux {R : Type} [CommRing R] (x y : R)
    (h : ∀ (P : Ideal R) (_ : P.IsMaximal), Ideal.Quotient.mk P x = 0 →
      Ideal.Quotient.mk P y = 0 → False) : IsCoprime x y := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P,hP,hsub⟩ := Ideal.exists_le_maximal _ hn
  rw [sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem] at hsub
  exact h P hP (Ideal.Quotient.eq_zero_iff_mem.mpr hsub.1)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hsub.2)

set_option maxHeartbeats 1500000 in
lemma twist (φ : Cb e f →+* 𝓞 K) (a b c h i : G) (W D : Cb e f)
    (hc : c=e*f^2*h^3) (ha : IsCoprime a c) (he : a^3+b^5=c^19)
    (hi : i^4=1) (hD : nm D=27*i) (hw : W*D=base e f (3^6))
    (s : G) (hs : quad (obj e f a (c^6*h)*D) = 3*s) (hu : IsCoprime s 3) :
    PrincipalStep φ a (c^6*h) 3 W := by
  let A := obj e f a (c^6*h)
  let C := A*D
  let B := φ.comp (base e f)
  have E0 : A*adj A = (base e f (-b))^5 := by
    rw [adj_id,← map_pow,show (-b)^5= -(b^5) by ring,← factor a b c h hc he]
    rfl
  have E1 : φ C * φ (adj C) = 27 * (B (i * -b))^5 := by
    have E : C*adj C = base e f 27 * (base e f (i * -b))^5 := by
      unfold C
      rw [adjProd,mul_mul_mul_comm,E0,adj_id D,hD,map_mul,map_mul,mul_pow,← map_pow _ i,
        show i^5=i by rw [pow_succ,hi,one_mul]]
      ring
    rw [← map_mul,E,map_mul,map_pow,map_ofNat,map_ofNat]
    rfl
  have E2 : φ (adj C) = (φ C)^2-3*B C.x*φ C+9*B s := by
    rw [adjQuad,show quad C=3*s from hs,map_add,map_sub,map_mul,map_pow]
    change _ - B (3*C.x) * _ + B (3*(3*s)) = _
    simp only [map_mul B,map_ofNat B]
    ring
  have E3 := E1
  rw [E2] at E3
  obtain ⟨Z,hZ⟩ := cubicDiv _ _ _ _ E3
  let Y := Z^2-B C.x*Z+B s
  have hY : φ (adj C) = 9*Y := by rw [E2,hZ]; unfold Y; ring
  have H : Z*Y=(B (i * -b))^5 := by
    rw [hZ,hY] at E1
    apply mul_left_cancel₀ (by norm_num : (27:𝓞 K) ≠ 0)
    rw [← E1]; ring
  have hW : φ (base e f 3)^5 * φ A = φ W * Z := by
    have H0 : C*W=base e f (3^6)*A := by unfold C; rw [← hw]; ring
    have hp := congrArg φ H0
    rw [map_mul,hZ,map_mul,map_pow,map_ofNat,map_pow,map_ofNat] at hp
    rw [map_ofNat,map_ofNat]
    apply mul_left_cancel₀ (by norm_num : (3:𝓞 K) ≠ 0)
    linear_combination -hp
  have co : IsCoprime Z Y := by
    apply coprimeAux
    intro P hP h0 h1
    let _ := Ideal.Quotient.field P
    let q := Ideal.Quotient.mk P
    let F := q.comp φ
    let L := q.comp B
    have h0' : q Z=0 := h0
    have h1' : q Y=0 := h1
    have ht : L s=0 := by
      unfold Y at h1'
      rw [map_add,map_sub,map_pow,map_mul,h0'] at h1'
      change q (B s) = 0
      simpa using h1'
    have h3 : (3 : 𝓞 K ⧸ P) ≠ 0 := by
      have H3 := hu.map L
      rw [ht,isCoprime_zero_left,map_ofNat] at H3
      exact H3.ne_zero
    have hD' : F (adj D) ≠ 0 := by
      have hi' : IsUnit i := isUnit_iff_exists_inv.mpr ⟨i^3,by rwa [← pow_succ']⟩
      have hp : F D * F (adj D) ≠ 0 := by
        rw [← map_mul,adj_id,hD,map_mul,map_ofNat,map_mul,map_ofNat]
        exact mul_ne_zero (by rw [show (27:𝓞 K ⧸ P)=3^3 by ring];exact pow_ne_zero _ h3)
          ((hi'.map (base e f)).map F).ne_zero
      exact right_ne_zero_of_mul hp
    have a0 : F A=0 := by
      have hp := congrArg q hW
      rw [map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat,map_mul,h0',mul_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ h3)
    have a1 : F (adj A)=0 := by
      have hp : F (adj C)=0 := by
        change q (φ (adj C))=0
        rw [hY,map_mul,h1',mul_zero]
      unfold C at hp
      rw [adjProd,map_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_right hD'
    have ha0 : L a=0 := by
      unfold A at a0 a1
      rw [adjObj,map_add,map_mul F (obj _ _ _ _),a0,zero_mul,add_zero] at a1
      change L (3*a^2)=0 at a1
      rw [map_mul,map_ofNat,map_pow] at a1
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp a1).resolve_left h3)
    have hb0 : L b=0 := by
      have hp := congrArg F E0
      rw [map_mul,a0,zero_mul,map_pow] at hp
      have hh : L (-b)=0 := eq_zero_of_pow_eq_zero hp.symm
      rwa [map_neg,neg_eq_zero] at hh
    have hcc := congrArg L he
    rw [map_add,map_pow,map_pow,map_pow,ha0,hb0] at hcc
    have hc0 : L c=0 := eq_zero_of_pow_eq_zero (by simpa using hcc.symm : (L c)^19=0)
    have hca := ha.map L
    rw [ha0,hc0,isCoprime_zero_left] at hca
    exact hca.ne_zero rfl
  obtain ⟨I,hI⟩ := fifthIdeal _ _ _ H co
  exact ⟨Z,I,hW,hI⟩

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

lemma mod3 (a b c r : G) (he : a^3+b^5=c^19) (hb : 3 ∣ b)
    (hr : multiple 3 (c^19-r^3)) : ∃ t, a=r+3*t := by
  have q : (3:G) ∣ c^19-r^3 := by simpa using (mult _ _).mpr hr
  rw [← he,add_sub_right_comm] at q
  have qb := dvd_pow hb (by decide : (5:ℕ) ≠ 0)
  have h0 := (dvd_add_left qb).mp q
  have H : (3:G) ∣ (a-r)^3 := by
    rw [show (a-r)^3=a^3-r^3+3*(a*r^2-a^2*r) by ring]
    exact dvd_add h0 (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := prime3.dvd_of_dvd_pow H
  exact ⟨t,by rw [← ht]; ring⟩

lemma skip3 (a b c r : G) (he : a^3+b^5=c^19)
    (hr : multiple 3 (c^19-r^3)) (h : ¬multiple 9 (c^19-r^3)) : IsCoprime b 3 := by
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

def lin (A D : Cb e f) : G :=
  2*(A*D).x*D.x-e*f*((A*D).y*D.z+(A*D).z*D.y)

lemma special (φ : Cb e f →+* 𝓞 K) (a b c h i r u : G) (W D : Cb e f)
    (hc : c=e*f^2*h^3) (ha : IsCoprime a c) (he : a^3+b^5=c^19) (hb : 3 ∣ b)
    (hr : multiple 3 (c^19-r^3)) (hi : i^4=1) (hD : nm D=27*i)
    (hw : W*D=base e f (3^6)) (hu : u^4=1)
    (h1 : multiple 9 (quad (obj e f r (c^6*h)*D)-3*u))
    (h2 : multiple 3 (lin (obj e f r (c^6*h)) D)) :
    PrincipalStep φ a (c^6*h) 3 W := by
  obtain ⟨t,rfl⟩ := mod3 _ _ _ _ he hb hr
  let A := obj e f r (c^6*h)
  have hm : (9:G) ∣ quad (A*D)-3*u := by simpa using (mult _ _).mpr h1
  have hl : (3:G) ∣ lin A D := by simpa using (mult _ _).mpr h2
  obtain ⟨m,hm⟩ := hm
  obtain ⟨l,hl⟩ := hl
  apply twist φ _ b c h i W D hc ha he hi hD hw (u+3*(m+t*l+t^2*quad D))
  · have q : quad (obj e f (r+3*t) (c^6*h)*D) =
        quad (A*D)+3*t*lin A D+9*t^2*quad D := by
      simp only [A,quad,lin,obj,times]
      ring
    rw [q,hl]
    linear_combination hm
  · apply IsCoprime.add_mul_left_left
    exact ⟨u^3,0,by rw [← pow_succ,hu,zero_mul,add_zero]⟩
end Cb


namespace Cb

def FieldOK (e f : G) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : Cb e f →+* 𝓞 K), Setup φ

lemma field0 (q : FieldOK ⟨-9,4⟩ ⟨1,0⟩) : F0 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨2,1⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field1 (q : FieldOK ⟨-7,7⟩ ⟨1,0⟩) : F1 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  by_cases hb : (3:G) ∣ b
  · right
    refine ⟨_,rfl,?_⟩
    apply special φ a b _ _ ⟨0,-1⟩ ⟨1,0⟩ ⟨-1,0⟩
      _ ⟨⟨0,3⟩,⟨-4,-4⟩,⟨2,0⟩⟩ (by decide) ha he hb (by unfold multiple; decide)
      (by decide) (by decide) (by decide) (by decide) (by unfold multiple; decide) (by unfold multiple; decide)
  · exact Or.inl (ordinary φ a b _ _ (by decide) ha (prime3.coprime_iff_not_dvd.mpr hb).symm he)

lemma field2 (q : FieldOK ⟨0,-5⟩ ⟨1,-1⟩) : F2 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  by_cases hb : (3:G) ∣ b
  · right
    refine ⟨_,rfl,?_⟩
    apply special φ a b _ _ ⟨0,1⟩ ⟨2,2⟩ ⟨0,1⟩
      _ ⟨⟨0,-3⟩,⟨0,2⟩,⟨-1,-1⟩⟩ (by decide) ha he hb (by unfold multiple; decide)
      (by decide) (by decide) (by decide) (by decide) (by unfold multiple; decide) (by unfold multiple; decide)
  · exact Or.inl (ordinary φ a b _ _ (by decide) ha (prime3.coprime_iff_not_dvd.mpr hb).symm he)

lemma field3 (q : FieldOK ⟨-1,0⟩ ⟨3,-1⟩) : F3 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨1,1⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field4 (q : FieldOK ⟨-10,1⟩ ⟨1,0⟩) : F4 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨1,0⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field5 (q : FieldOK ⟨-6,13⟩ ⟨1,-1⟩) : F5 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨2,0⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field6 (q : FieldOK ⟨-3,14⟩ ⟨1,-1⟩) : F6 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨1,0⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field7 (q : FieldOK ⟨2,-3⟩ ⟨1,0⟩) : F7 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨0,1⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field8 (q : FieldOK ⟨-9,5⟩ ⟨1,0⟩) : F8 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨1,2⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

lemma field9 (q : FieldOK ⟨-10,3⟩ ⟨1,0⟩) : F9 := by
  obtain ⟨K,_,_,φ,S⟩ := q
  refine ⟨K,_,_,φ,S,?_⟩
  intro a b ha _ he
  left
  exact ordinary φ a b _ _ (by decide) ha
    (skip3 a b _ ⟨2,2⟩ he (by unfold multiple; decide) (by unfold multiple; decide)) he

theorem reduceToFields
    (k0 : FieldOK ⟨-9,4⟩ ⟨1,0⟩) (k1 : FieldOK ⟨-7,7⟩ ⟨1,0⟩)
    (k2 : FieldOK ⟨0,-5⟩ ⟨1,-1⟩) (k3 : FieldOK ⟨-1,0⟩ ⟨3,-1⟩)
    (k4 : FieldOK ⟨-10,1⟩ ⟨1,0⟩) (k5 : FieldOK ⟨-6,13⟩ ⟨1,-1⟩)
    (k6 : FieldOK ⟨-3,14⟩ ⟨1,-1⟩) (k7 : FieldOK ⟨2,-3⟩ ⟨1,0⟩)
    (k8 : FieldOK ⟨-9,5⟩ ⟨1,0⟩) (k9 : FieldOK ⟨-10,3⟩ ⟨1,0⟩) : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([776, 784, 800, 808, 820, 832, 848, 872] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) :=
  reduction (field0 k0) (field1 k1) (field2 k2) (field3 k3) (field4 k4)
    (field5 k5) (field6 k6) (field7 k7) (field8 k8) (field9 k9)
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

lemma noncube {e f : G} (n : ℕ) (h : n^3 < (e*f^2).norm.natAbs ∧
    (e*f^2).norm.natAbs < (n+1)^3) : ∀ r : L, r^3 ≠ inc e*(inc f)^2 := by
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
  rcases le_or_gt x.norm.natAbs n with hl|hl
  · exact h.1.not_ge (Nat.pow_le_pow_left hl _)
  · exact h.2.not_ge (Nat.pow_le_pow_left hl _)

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
  simp [Module.finrank_prod]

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
    Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma construct (n : ℕ) (h : n^3 < (a*b^2).norm.natAbs ∧ (a*b^2).norm.natAbs < (n+1)^3)
    (ha : Squarefree a) (hb : Squarefree b) (hc : IsCoprime a b)
    (need : Required a b) : FieldOK a b := by
  let _ : Field (Ext a b) := (fieldOf (noncube n h)).toField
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
lemma need0 (h : Required ⟨-9,4⟩ ⟨1,0⟩) : FieldOK ⟨-9,4⟩ ⟨1,0⟩ :=
  construct 4 (by decide) (sfPrime (by decide))
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

lemma need1 (h : Required ⟨-7,7⟩ ⟨1,0⟩) : FieldOK ⟨-7,7⟩ ⟨1,0⟩ :=
  construct 4 (by decide) (sfTwo ⟨-1,1⟩ ⟨7,0⟩ (by decide) ⟨⟨3,3⟩,⟨1,0⟩,by decide⟩ (by decide) sfSeven)
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

lemma need2 (h : Required ⟨0,-5⟩ ⟨1,-1⟩) : FieldOK ⟨0,-5⟩ ⟨1,-1⟩ :=
  construct 4 (by decide) (sfTwo ⟨-1,-2⟩ ⟨2,1⟩ (by decide) ⟨⟨0,-1⟩,⟨1,-1⟩,by decide⟩ (by decide) (sfPrime (by decide)))
    (sfPrime (by decide)) ⟨⟨-1,0⟩,⟨3,-2⟩,by decide⟩ h

lemma need3 (h : Required ⟨-1,0⟩ ⟨3,-1⟩) : FieldOK ⟨-1,0⟩ ⟨3,-1⟩ :=
  construct 4 (by decide) (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
    (sfTwo ⟨1,-1⟩ ⟨2,1⟩ (by decide) ⟨⟨0,-1⟩,⟨1,0⟩,by decide⟩ (by decide) (sfPrime (by decide))) ⟨⟨-1,0⟩,⟨0,0⟩,by decide⟩ h

lemma need4 (h : Required ⟨-10,1⟩ ⟨1,0⟩) : FieldOK ⟨-10,1⟩ ⟨1,0⟩ :=
  construct 4 (by decide) (sfPrime (by decide))
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

lemma need5 (h : Required ⟨-6,13⟩ ⟨1,-1⟩) : FieldOK ⟨-6,13⟩ ⟨1,-1⟩ :=
  construct 9 (by decide) (sfTwo ⟨-2,1⟩ ⟨5,-4⟩ (by decide) ⟨⟨-1,-3⟩,⟨0,-1⟩,by decide⟩ (by decide) (sfPrime (by decide)))
    (sfPrime (by decide)) ⟨⟨-1,0⟩,⟨-9,4⟩,by decide⟩ h

lemma need6 (h : Required ⟨-3,14⟩ ⟨1,-1⟩) : FieldOK ⟨-3,14⟩ ⟨1,-1⟩ :=
  construct 9 (by decide) (sfTwo ⟨1,2⟩ ⟨5,4⟩ (by decide) ⟨⟨-1,-3⟩,⟨0,1⟩,by decide⟩ (by decide) (sfPrime (by decide)))
    (sfPrime (by decide)) ⟨⟨-1,0⟩,⟨-8,6⟩,by decide⟩ h

lemma need7 (h : Required ⟨2,-3⟩ ⟨1,0⟩) : FieldOK ⟨2,-3⟩ ⟨1,0⟩ :=
  construct 2 (by decide) (sfPrime (by decide))
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

lemma need8 (h : Required ⟨-9,5⟩ ⟨1,0⟩) : FieldOK ⟨-9,5⟩ ⟨1,0⟩ :=
  construct 4 (by decide) (sfTwo ⟨-1,1⟩ ⟨7,2⟩ (by decide) ⟨⟨2,4⟩,⟨1,0⟩,by decide⟩ (by decide) (sfPrime (by decide)))
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

lemma need9 (h : Required ⟨-10,3⟩ ⟨1,0⟩) : FieldOK ⟨-10,3⟩ ⟨1,0⟩ :=
  construct 4 (by decide) (sfPrime (by decide))
    (IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide))) ⟨⟨0,0⟩,⟨1,0⟩,by decide⟩ h

theorem reduceToClassNumbers
    (h0 : Required ⟨-9,4⟩ ⟨1,0⟩) (h1 : Required ⟨-7,7⟩ ⟨1,0⟩)
    (h2 : Required ⟨0,-5⟩ ⟨1,-1⟩) (h3 : Required ⟨-1,0⟩ ⟨3,-1⟩)
    (h4 : Required ⟨-10,1⟩ ⟨1,0⟩) (h5 : Required ⟨-6,13⟩ ⟨1,-1⟩)
    (h6 : Required ⟨-3,14⟩ ⟨1,-1⟩) (h7 : Required ⟨2,-3⟩ ⟨1,0⟩)
    (h8 : Required ⟨-9,5⟩ ⟨1,0⟩) (h9 : Required ⟨-10,3⟩ ⟨1,0⟩) : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([776, 784, 800, 808, 820, 832, 848, 872] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) :=
  reduceToFields (need0 h0) (need1 h1) (need2 h2) (need3 h3) (need4 h4)
    (need5 h5) (need6 h6) (need7 h7) (need8 h8) (need9 h9)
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
    fin_cases i <;> simp [zsmul_eq_mul]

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
end G19
