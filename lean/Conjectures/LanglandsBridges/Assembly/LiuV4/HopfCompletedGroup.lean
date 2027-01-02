import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfGroundPoints
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {F L A : Type} [Field F] [Field L] {m : ℕ}
  [TopologicalSpace L] [IsTopologicalDivisionRing L] [CommRing A] [HopfAlgebra F A]

theorem completedGroup {H : Subgroup (U (Fin m) (B F))}
    (e : B F →+* L) (cl : ClosedModel H) (h : DefinedOver F H)
    (u : (Matrix (Fin m) (Fin m) A)ˣ)
    (sur : Function.Surjective (aeval (coords u) : MvPolynomial (Index m) F →ₐ[F] A))
    (ker : ∀ p : MvPolynomial (Index m) F, aeval (coords u) p=0 ↔
      ∀ y ∈ H,eval₂ (algebraMap F (B F)) (coords y) p=0)
    (mul : ∀ (C:Type) [CommRing C] [Algebra F C], ∀ x y : WithConv (A →ₐ[F] C),
      (image u (x*y).ofConv).val = (image u x.ofConv).val * (image u y.ofConv).val) :
    let : Algebra F (ground e) := (incl e).toAlgebra
    ∃ j : WithConv (A →ₐ[F] ground e) ≃* localGroup e cl,
      ∀ x i, coords (j x).val i = (ground e).subtype (x.ofConv (coords u i)) := by
  let : Algebra F (ground e) := (incl e).toAlgebra
  let f := (ground e).subtype
  obtain ⟨w,hw,inj,im⟩ := allPoints (C:=ground e) u sur (mul (ground e))
  have crit (g : U (Fin m) (ground e)) :
      ICv.mp f g ∈ localGroup e cl ↔ ∃ x, w x = g := by
    rw [groundCriterion e cl h,im]
    exact ⟨fun hg p hp => hg p ((ker p).mp hp),fun hg p hp => hg p ((ker p).mpr hp)⟩
  let j := ((ICv.mp f).comp w).codRestrict (localGroup e cl)
    (fun x => (crit (w x)).mpr ⟨x,rfl⟩)
  have bij : Function.Bijective j := by
    constructor
    · intro x y hxy
      apply inj
      apply Units.ext
      apply Matrix.ext
      intro i k
      apply f.injective
      exact congrArg (fun a : localGroup e cl => a.val.val i k) hxy
    · intro a
      obtain ⟨g,hg⟩ := groundLift e a.val a.property.2
      obtain ⟨x,hx⟩ := (crit g).mp (hg.symm ▸ a.property)
      exact ⟨x,Subtype.ext ((congrArg (ICv.mp f) hx).trans hg)⟩
  refine ⟨MulEquiv.ofBijective j bij,?_⟩
  intro x i
  change coords (ICv.mp f (w x)) i = _
  rw [hw,← entry u x.ofConv i]
  rcases i with ⟨b,a,c⟩
  cases b <;> rfl
#print axioms completedGroup
end LiuGlobalTransfer.Hopf
