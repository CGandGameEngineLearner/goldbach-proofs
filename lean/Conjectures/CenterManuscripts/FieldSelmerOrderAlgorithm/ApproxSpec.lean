import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

def ApproxSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (z : G K → B E) (v : HeightOneSpectrum (𝓞 K)),
    let V := v.adicCompletion K
    ∀ ι : L K →ₐ[K] L V,
    (∃ P : (E.toAffine.baseChange (L V)).Point, ∀ (τ : G V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
        Affine.Point.map (W' := E.toAffine) ι (z σ) =
          Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P) →
    ∃ Q : B E, ∀ (τ : G V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
        Affine.Point.map (W' := E.toAffine) ι (z σ) =
          Affine.Point.map (W' := E.toAffine) τ.toAlgHom
            (Affine.Point.map (W' := E.toAffine) ι Q) -
          Affine.Point.map (W' := E.toAffine) ι Q

end
end PRank
