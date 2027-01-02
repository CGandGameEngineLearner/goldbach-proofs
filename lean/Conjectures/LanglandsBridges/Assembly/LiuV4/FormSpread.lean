import Conjectures.LanglandsBridges.Assembly.LiuV4.SixInputs
namespace LiuGlobalTransfer.Form
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {H : Subgroup (G I B)} {Q : Subgroup (G J B)}

def ClosedModel (H : Subgroup (G I B)) :=
  ∀ x : G I B, (∀ f : MvPolynomial (Z I) B, (∀ y ∈ H, eval (coord y) f = 0) →
    eval (coord x) f = 0) → x ∈ H

def Point {A : Type} [CommRing A] (e : B →+* A) (H : Subgroup (G I B)) (x : G I A) :=
  ∀ f : MvPolynomial (Z I) B, (∀ y ∈ H, eval (coord y) f = 0) → eval₂Hom e (coord x) f = 0

theorem natEv {A D : Type} [CommRing A] [CommRing D] (e : B →+* A) (i : A →+* D)
    (x : G I A) (f : MvPolynomial (Z I) B) :
    i (eval₂Hom e (coord x) f) = eval₂Hom (i.comp e) (coord (mp i x)) f := by
  have h : (fun z => i (coord x z)) = coord (mp i x) := by
    funext ⟨s,j,k⟩
    cases s <;> rfl
  rw [MvPolynomial.map_eval₂Hom,h]

theorem spread (ι : B →+* E) (closed : ClosedModel H)
    (P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A)
    (nat : ∀ {A D : Type} [CommRing A] [CommRing D] (i : A →+* D) (e : B →+* A) (x y : G I A),
      i (P e x y) = P (i.comp e) (mp i x) (mp i y))
    (hz : ∀ x y : H, P (RingHom.id B) x.val y.val = 0)
    {x y : G I E} (hx : Point ι H x) (hy : Point ι H y) : P ι x y = 0 := by
  classical
  by_contra he
  let := ι.toAlgebra
  let t := P ι x y
  let D := insert t⁻¹ (Set.range (coord x) ∪ Set.range (coord y))
  let A := Algebra.adjoin B D
  have : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_range _).union (Set.finite_range _)).insert _)
  let i := A.val.toRingHom
  let j := algebraMap B A
  obtain ⟨a,ha⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_range_self z))))
  obtain ⟨b,hb⟩ := ICv.lift A y (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self z))))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  obtain ⟨φ⟩ := AscDiff.point B A
  let g := φ.toRingHom
  have gj : g.comp j = RingHom.id B := RingHom.ext fun z => φ.commutes z
  have ij : i.comp j = ι := rfl
  have liftPoint (v : G I A) (h : Point ι H (mp i v)) : mp g v ∈ H := by
    apply closed
    intro f hf
    have ha : eval₂Hom j (coord v) f = 0 := inj (by rw [natEv,ij,h f hf,map_zero])
    change eval₂Hom (RingHom.id B) (coord (mp g v)) f = 0
    rw [← gj,← natEv,ha,map_zero]
  have m0 : g (P j a b) = 0 := by
    rw [nat,gj]
    exact hz ⟨_,liftPoint a (by rw [show mp i a = x from ha]; exact hx)⟩
      ⟨_,liftPoint b (by rw [show mp i b = y from hb]; exact hy)⟩
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have r : P j a b * u = 1 := inj (by
    rw [map_mul,nat,ij,show mp i a = x from ha,show mp i b = y from hb,map_one]
    exact mul_inv_cancel₀ he)
  have z := congrArg g r
  rw [map_mul,m0,zero_mul,map_one] at z
  exact zero_ne_one z
end LiuGlobalTransfer.Form
