import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfPointTopology
import Conjectures.LanglandsBridges.V4HyperspecialHopfMatrixModel
import Conjectures.LanglandsBridges.Assembly.LiuV4.FormCarries
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
variable {F A : Type} [Field F] {m : ℕ} [CommRing A] [HopfAlgebra F A]

theorem equalOnGenerators {L : Type} [Field L] (u : (Matrix (Fin m) (Fin m) A)ˣ)
    (sur : Function.Surjective (aeval (coords u) : MvPolynomial (Index m) F →ₐ[F] A))
    (x y : A →+* L) (base : x.comp (algebraMap F A) = y.comp (algebraMap F A))
    (h : ∀ i, x (coords u i) = y (coords u i)) : ∀ a, x a = y a := by
  intro a
  obtain ⟨p,rfl⟩ := sur a
  rw [aeval_eq_eval₂Hom,map_eval₂Hom,map_eval₂Hom,base]
  simp_rw [h]

theorem diagonal {H : Subgroup (U (Fin m) (B F))}
    (u : (Matrix (Fin m) (Fin m) A)ˣ)
    (sur : Function.Surjective (aeval (coords u) : MvPolynomial (Index m) F →ₐ[F] A))
    (E : (WithConv (A →ₐ[F] B F))ˣ ≃* H)
    (ev : ∀ x i, coords (E x).val i = x.val.ofConv (coords u i))
    {P : Type} (L : P → Type) [∀ v, Field (L v)] (e : ∀ v, B F →+* L v)
    (x : ∀ v, U (Fin m) (L v))
    (φ : ∀ v, A →+* L v)
    (hφ : ∀ v a, φ v (algebraMap F A a) = e v (algebraMap F (B F) a))
    (hx : ∀ v i, coords (x v) i = φ v (coords u i)) :
    (∃ y : A →ₐ[F] F, ∀ v a, φ v a = e v (algebraMap F (B F) (y a))) ↔
    (∃ z : H, (∀ i j, ∃ a : F, algebraMap F (B F) a = z.val.val i j) ∧
       ∀ v, x v = ICv.mp (e v) z.val) := by
  constructor
  · rintro ⟨y,hy⟩
    let g : WithConv (A →ₐ[F] B F) := WithConv.toConv ((Algebra.ofId F (B F)).comp y)
    let z : (WithConv (A →ₐ[F] B F))ˣ := (HopfD.unitP (B F) g).unit
    refine ⟨E z,fun i j => ⟨y (coords u (true,i,j)),(ev z (true,i,j)).symm⟩,?_⟩
    intro v
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact ((hx v (true,i,j)).trans (hy v _)).trans (congrArg (e v) (ev z (true,i,j)).symm)
  · rintro ⟨z,hz,hx'⟩
    obtain ⟨w,rfl⟩ := E.surjective z
    obtain ⟨y,hy,_⟩ := (rationalPoint (E w).val (coords u) sur w.val.ofConv (ev w)).mpr hz
    refine ⟨y,?_⟩
    intro v
    apply equalOnGenerators u sur (φ v) (((e v).comp (algebraMap F (B F))).comp y.toRingHom)
    · ext a
      change φ v (algebraMap F A a) = e v (algebraMap F (B F) (y (algebraMap F A a)))
      rw [hφ,y.commutes]
      rfl
    · intro i
      change φ v (coords u i) = e v (algebraMap F (B F) (y (coords u i)))
      rw [hy,← ev,← hx,hx']
      rcases i with ⟨b,k,l⟩
      cases b <;> rfl
#print axioms diagonal
end LiuGlobalTransfer.Hopf
