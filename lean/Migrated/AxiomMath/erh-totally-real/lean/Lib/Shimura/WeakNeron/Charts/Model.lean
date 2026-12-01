import Lib.General.Geometry.LineBundles

/-! # Marked smooth models over a discrete valuation ring -/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace New.WeakNeron

variable (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K]

/-- A smooth separated quasi-compact model with its specified generic-fibre identification. -/
structure Model (A : Over (Spec (.of K))) where
  Y : Over (Spec (.of R))
  e : (Over.pullback (specMap (algebraMap R K))).obj Y ≅ A
  smooth : Smooth Y.hom
  sep : IsSeparated Y.hom
  qc : QuasiCompact Y.hom
variable {R} {A : Over (Spec (.of K))}

/-- The generic-fibre inclusion determined by the marking. -/
def Model.j (M : Model R A) : A.left ⟶ M.Y.left := M.e.inv.left ≫ pullback.fst M.Y.hom (specMap (algebraMap R K))

/-- The set of points lying over the closed point. -/
def Model.sp [IsLocalRing R] (M : Model R A) : Set M.Y.left := {y | M.Y.hom y = IsLocalRing.closedPoint R}

/-- Irreducibility and nonemptiness of the special fibre. -/
def Model.Irr [IsLocalRing R] (M : Model R A) : Prop := IsIrreducible M.sp

/-- The lifting property for points over unramified extensions of DVRs. -/
def HasWeakNeronLifting [IsLocalRing R] {I : Type} (M : I → Model R A) : Prop :=
  ∀ (R' K' : Type) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [Field K'] [Algebra R' K']
    [IsFractionRing R' K'], (IsLocalRing.maximalIdeal R).map (algebraMap R R') = IsLocalRing.maximalIdeal R' →
    ∀ a : Spec (.of K') ⟶ A.left, a ≫ A.hom ≫ specMap (algebraMap R K) = specMap ((algebraMap R' K').comp (algebraMap R R')) →
      ∃ (i : I) (b : Spec (.of R') ⟶ (M i).Y.left), b ≫ (M i).Y.hom = specMap (algebraMap R R') ∧ specMap (algebraMap R' K') ≫ b = a ≫ (M i).j

end New.WeakNeron
