import Conjectures.LanglandsBridges.Assembly.Geometry.Stages
import Conjectures.LanglandsBridges.Assembly.Geometry.NormalBigCell
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace LiuRoot
variable {S X Y : Scheme.{0}} {I : Type} {U : I → X.Opens} {D : Square U}

def BigFibers (f : X ⟶ S) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    RationalFiber (pullback f s) K

def canonicalRoot (f : X ⟶ S) [IsProper f] (b : S ⟶ X) (hb : b ≫ f = 𝟙 S)
    (z : Root D b) (a : S ⟶ Spec (.of ℂ)) (h : BigFibers f) : Root D (𝟙 X) :=
  (proper_big_cell f b hb z a h).choose

theorem canonical_restrict (j : Y ⟶ X) (E : Square (fun i => j ⁻¹ᵁ U i))
    (ha : ∀ i, E.a i = j.app _ (D.a i))
    (hd : ∀ i k, E.d i k = j.app _ (D.d i k))
    (f : X ⟶ S) [IsProper f] (g : Y ⟶ S) [IsProper g]
    (b : S ⟶ Y) (hb : b ≫ g = 𝟙 S) (hj : j ≫ f = g)
    (z : Root D (b ≫ j)) (w : Root E b) (hw : ∀ i, z.x i = w.x i)
    (a : S ⟶ Spec (.of ℂ)) (hf : BigFibers f) (hg : BigFibers g) :
    ∀ i, (canonicalRoot g b hb w a hg).x i =
      j.app _ ((canonicalRoot f (b ≫ j) (by rw [Category.assoc,hj,hb]) z a hf).x i) := by
  have h : (b ≫ j) ≫ f = 𝟙 S := by rw [Category.assoc,hj,hb]
  apply stage_compatibility j E ha hd g b hb w a
  · intro K _ _ s
    have := (hg K s).1
    exact ⟨inferInstance,inferInstance,rational_frame E _ (hg K s)⟩
  · intro i
    exact (eq_of_heq ((proper_big_cell f _ h z a hf).choose_spec.1.2 i)).trans (hw i)
  · exact (proper_big_cell g b hb w a hg).choose_spec.1
end LiuRoot
#print axioms LiuRoot.canonical_restrict
