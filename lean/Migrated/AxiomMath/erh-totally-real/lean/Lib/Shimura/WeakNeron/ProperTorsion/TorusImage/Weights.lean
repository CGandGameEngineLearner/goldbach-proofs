import Lib.Shimura.WeakNeron.ProperTorsion.Arcs.TorusOpen

/-! # Characters and semi-invariants of a split torus action -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

def charUnit (S : Scheme.{0}) (X : Type) [AddCommGroup X] (χ : X) :
    Γ((splitTorus S X).left, ⊤)ˣ :=
  splitTorusPointsEquiv S X _ (𝟙 _) (Multiplicative.ofAdd χ)

theorem splitTorusPointsEquiv_val (S : Scheme.{0}) (X : Type) [AddCommGroup X] (Z : Over S)
    (t : Z ⟶ splitTorus S X) (χ : X) :
    (splitTorusPointsEquiv S X Z t (Multiplicative.ofAdd χ)).val =
      t.left.appTop.hom (charUnit S X χ).val := by
  change (coord t).hom _ = t.left.appTop.hom ((coord (𝟙 (splitTorus S X))).hom _)
  simp only [coord, Over.id_left, Category.id_comp, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]

def Wt {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] (i : splitTorus S X ⟶ G) (V : G.left.Opens)
    (u : Γ(G.left, V)) (χ : X) : Prop :=
  ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (h₁ : ⊤ ≤ ((t ≫ i) * g).left ⁻¹ᵁ V) (h₂ : ⊤ ≤ g.left ⁻¹ᵁ V),
    (((t ≫ i) * g).left.appLE _ ⊤ h₁).hom u = t.left.appTop.hom (charUnit S X χ).val * (g.left.appLE _ ⊤ h₂).hom u

def GoodOpen {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] (i : splitTorus S X ⟶ G) (V : G.left.Opens) : Prop :=
  IsAffineOpen V ∧ (snd (splitTorus S X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ V ∧
    ∃ u : Multiplicative X →* Γ(G.left, V)ˣ, ∀ χ, Wt i V (u (Multiplicative.ofAdd χ)).val χ

end New.WeakNeron.ProperTorsion
