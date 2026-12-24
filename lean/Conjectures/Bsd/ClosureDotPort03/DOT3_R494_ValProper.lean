import Conjectures.Bsd.ClosureC15ValuativeCurveExtension

/-!
Private source port adapted from Hengbote/math commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
EC/Metric/ValProper.lean blob b2a4783d2c3a40e6e02374683b879ea3f45f7480.
Current accepted geometric provider blob 793d29c9c05cc6b93306f77d84a3372cc4402e05
supplies the fifth conjunct for Curve.X. Uses only SeedEcTower geometry.
No new metric or smoothness assumption. NEED-PC1 strict dependency and trusted-principle review.
-/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory Function

variable {A : Type} [CommRing A]
variable {X Y : Space A}

/-- Every field-valued point extends uniquely to valuation subrings (over the base). -/
class ValProper (X : Space A) : Prop where
  bijective {K : Type} [Field K] (O : ValuationSubring K)
    [Algebra A O] [Algebra A K] (f : O →ₐ[A] K) (hf : ∀ x, f x = x) :
    Bijective (X.mapOne (R := LR.of A O) (S := LR.of A K) f)

instance : (pt A).ValProper where
  bijective _ _ _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩

instance [X.ValProper] [Y.ValProper] : (X.prod Y).ValProper where
  bijective O _ _ f hf := (ValProper.bijective (X := X) O f hf).prodMap
    (ValProper.bijective (X := Y) O f hf)

instance {ι : Type} {F : ι → Space A} [∀ i, (F i).ValProper] :
    (pi F).ValProper where
  bijective O _ _ f hf := by
    have h i := ValProper.bijective (X := F i) O f hf
    constructor
    · intro _ _ he
      exact funext fun i => (h i).1 (congrFun he i)
    · intro y
      choose x hx using fun i => (h i).2 (y i)
      exact ⟨x, funext hx⟩

instance [X.ValProper] {B : Type} [CommRing B] (φ : A →+* B) :
    (X.base φ).ValProper where
  bijective {K} _ O _ _ f hf := by
    let : Algebra A O := ((LR.of B O).restrict φ).alg
    let : Algebra A K := ((LR.of B K).restrict φ).alg
    let g : O →ₐ[A] K := ⟨f.toRingHom, fun x => f.commutes (φ x)⟩
    exact ValProper.bijective (X := X) O g hf

instance (E : Conjectures.Bsd.SeedEcTower.Curve) :
    (Conjectures.Bsd.SeedEcTower.Curve.X E A).ValProper where
  bijective {K} _ O _ _ f hf := by
    exact (Conjectures.Bsd.ClosureC15ValuativeCurveExtension E K O).2.2.2.2 A f hf

end Conjectures.Bsd.SeedEcTower.AG.Space
