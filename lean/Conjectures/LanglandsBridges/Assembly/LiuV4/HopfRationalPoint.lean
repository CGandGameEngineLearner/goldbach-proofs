import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenRational
namespace LiuGlobalTransfer
open Twisted
variable {F B A : Type} [Field F] [Field B] [Algebra F B] [CommRing A] [Algebra F A]
theorem rationalCoordinates {n : ℕ} (x : (Mat B n)ˣ)
    (h : ∀ i j, ∃ a : F, algebraMap F B a = x.val i j) :
    ∀ z, ∃ a : F, algebraMap F B a = point x z := by
  classical
  choose u hu using h
  let y : Mat F n := Matrix.of u
  let f := algebraMap F B
  have he : f.mapMatrix y = x.val := Matrix.ext hu
  have hy : IsUnit y := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    have hd := (Matrix.isUnit_iff_isUnit_det x.val).mp x.isUnit
    rw [← he, ← RingHom.map_det, hz, map_zero] at hd
    exact hd.ne_zero rfl
  have hx : Units.map f.mapMatrix.toMonoidHom hy.unit = x := Units.ext he
  rw [← hx]
  rintro ⟨b,i,j⟩
  cases b
  · exact ⟨hy.unit.inv i j,rfl⟩
  · exact ⟨hy.unit.val i j,rfl⟩

theorem rationalGenerators {I : Type} (u : I → A)
    (gen : Function.Surjective (MvPolynomial.aeval u : MvPolynomial I F →ₐ[F] A))
    (x : A →ₐ[F] B) (hu : ∀ i, ∃ a : F, algebraMap F B a = x (u i)) :
    ∃! y : A →ₐ[F] F, ∀ a, algebraMap F B (y a) = x a := by
  classical
  choose v hv using hu
  have all : ∀ a, ∃ b : F, algebraMap F B b = x a := by
    intro a
    obtain ⟨p,rfl⟩ := gen a
    refine ⟨MvPolynomial.aeval v p,?_⟩
    change (Algebra.ofId F B) (MvPolynomial.aeval v p) = _
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun g : I → B => MvPolynomial.aeval g p) (funext hv)
  choose f hf using all
  have inj := (algebraMap F B).injective
  let y : A →ₐ[F] F := {
    toFun := f
    map_one' := inj (by rw [hf,map_one,map_one])
    map_zero' := inj (by rw [hf,map_zero,map_zero])
    map_add' := fun a b => inj (by rw [hf,map_add,map_add,hf,hf])
    map_mul' := fun a b => inj (by rw [hf,map_mul,map_mul,hf,hf])
    commutes' := fun r => inj (by rw [hf,x.commutes]; rfl) }
  refine ⟨y,hf,?_⟩
  intro z hz
  exact AlgHom.ext fun a => inj ((hz a).trans (hf a).symm)

theorem rationalPoint {n : ℕ} (x : (Mat B n)ˣ) (u : Bool × Fin n × Fin n → A)
    (gen : Function.Surjective (MvPolynomial.aeval u : MvPolynomial _ F →ₐ[F] A))
    (φ : A →ₐ[F] B) (ev : ∀ i, point x i = φ (u i)) :
    (∃! y : A →ₐ[F] F, ∀ a, algebraMap F B (y a) = φ a) ↔
    (∀ i j, ∃ a : F, algebraMap F B a = x.val i j) := by
  constructor
  · rintro ⟨y,hy,_⟩ i j
    exact ⟨_,(hy (u (true,i,j))).trans (ev (true,i,j)).symm⟩
  · intro h
    apply rationalGenerators u gen φ
    intro i
    rw [← ev]
    exact rationalCoordinates x h i
#print axioms rationalPoint
end LiuGlobalTransfer
