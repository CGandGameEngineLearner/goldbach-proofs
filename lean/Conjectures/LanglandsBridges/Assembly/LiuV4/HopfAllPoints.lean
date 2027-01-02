import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfRationalPoint
namespace LiuGlobalTransfer.Hopf
open Twisted
variable {F A C : Type} [Field F] [CommRing A] [HopfAlgebra F A]
    [CommRing C] [Algebra F C] {m : ℕ}
noncomputable section
abbrev Index (m : ℕ) := Bool × Fin m × Fin m
def coords {R : Type} [CommRing R] (x : (Mat R m)ˣ) (i : Index m) : R :=
  if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
def image (U : (Mat A m)ˣ) (x : A →ₐ[F] C) : (Mat C m)ˣ :=
  Units.map x.toRingHom.mapMatrix.toMonoidHom U
lemma entry (U : (Mat A m)ˣ) (x : A →ₐ[F] C) (i : Index m) :
    coords (image U x) i = x (coords U i) := by
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

theorem allPoints (U : (Mat A m)ˣ)
    (sur : Function.Surjective (MvPolynomial.aeval (coords U) : MvPolynomial _ F →ₐ[F] A))
    (mul : ∀ x y : WithConv (A →ₐ[F] C),
      (image U (x*y).ofConv).val = (image U x.ofConv).val * (image U y.ofConv).val) :
    ∃ e : WithConv (A →ₐ[F] C) →* (Mat C m)ˣ,
      (∀ x, e x = image U x.ofConv) ∧ Function.Injective e ∧
      ∀ g : (Mat C m)ˣ, (∃ x, e x = g) ↔ ∀ p : MvPolynomial (Index m) F,
        MvPolynomial.aeval (coords U) p = 0 → MvPolynomial.aeval (coords g) p = 0 := by
  let gen : MvPolynomial (Index m) F →ₐ[F] A := MvPolynomial.aeval (coords U)
  have hom : ∀ x y : WithConv (A →ₐ[F] C),
      image U (x*y).ofConv = image U x.ofConv * image U y.ofConv :=
    fun x y => Units.ext (mul x y)
  let e : WithConv (A →ₐ[F] C) →* (Mat C m)ˣ := {
    toFun := fun x => image U x.ofConv
    map_one' := by
      have h := hom 1 1
      rw [one_mul] at h
      exact mul_left_cancel ((mul_one _).trans h).symm
    map_mul' := hom }
  have ev (x : WithConv (A →ₐ[F] C)) (p : MvPolynomial (Index m) F) :
      x.ofConv (gen p) = MvPolynomial.aeval (coords (e x)) p := by
    unfold gen
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun f : Index m → C => MvPolynomial.aeval f p)
      (funext fun i => (entry U x.ofConv i).symm)
  refine ⟨e,fun _ => rfl,?_,?_⟩
  · intro x y h
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    obtain ⟨p,hp⟩ := sur a
    change gen p = a at hp
    rw [← hp,ev,ev,h]
  intro g
  constructor
  · rintro ⟨x,rfl⟩ p hp
    change gen p = 0 at hp
    rw [← ev,hp,map_zero]
  intro hg
  let φ : MvPolynomial (Index m) F →ₐ[F] C := MvPolynomial.aeval (coords g)
  have hk : RingHom.ker gen.toRingHom ≤ RingHom.ker φ.toRingHom := fun p h => hg p h
  let x := AlgHom.liftOfSurjective gen sur φ hk
  refine ⟨WithConv.toConv x,Units.ext ?_⟩
  ext i j
  have eq := AlgHom.liftOfSurjective_apply gen sur φ hk (MvPolynomial.X (true,i,j))
  change x (MvPolynomial.aeval (coords U) (MvPolynomial.X (true,i,j))) =
    MvPolynomial.aeval (coords g) (MvPolynomial.X (true,i,j)) at eq
  rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X] at eq
  exact eq
#print axioms allPoints
end
end LiuGlobalTransfer.Hopf
