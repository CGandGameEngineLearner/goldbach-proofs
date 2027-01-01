import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Bernstein
import Mathlib.CategoryTheory.Adjunction.Basic

namespace LanglandsBCKit.LocalInterfaces

/-! Second adjunction tested on compact inductions. The functors need
only preserve the indicated generating families. -/

noncomputable section
namespace LanglandsBCLocal

universe u
open scoped CategoryTheory

variable {G M : Type u} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]

namespace Coset

variable [IsTopologicalGroup M] (F : SmoothRep.{u,u} M ⥤ SmoothRep.{u,u} G)

def Generated : Prop :=
  ∀ (X : SmoothRep.{u,u} M) (v : (F.obj X).obj.V),
    v ∈ Submodule.span ℂ {w | ∃ (K : Level M) (f : generator K.val ⟶ X)
      (t : (F.obj (generator K.val)).obj.V), (F.map f).hom.hom t = w}

theorem detectEnd (h : Generated F) (a : ∀ X, F.obj X ⟶ F.obj X)
    (natural : ∀ {X Y} (f : X ⟶ Y), F.map f ≫ a Y = a X ≫ F.map f)
    (test : ∀ K : Level M, a (generator K.val) = 𝟙 (F.obj (generator K.val)))
    (X : SmoothRep.{u,u} M) : a X = 𝟙 (F.obj X) := by
  apply smoothExt
  intro v
  change (a X).hom.hom v = v
  induction h X v using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨K, f, t, rfl⟩ := hw
    have e := natural f
    rw [test K, CategoryTheory.Category.id_comp] at e
    exact congrArg (fun g => (smoothHom _ _ g) t) e
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

end Coset

variable (I : SmoothRep.{u,u} M ⥤ SmoothRep.{u,u} G)
  (R : SmoothRep.{u,u} G ⥤ SmoothRep.{u,u} M)
  (η : 𝟭 (SmoothRep.{u,u} M) ⟶ I ⋙ R)
  (ε : R ⋙ I ⟶ 𝟭 (SmoothRep.{u,u} G))

def leftComposite (X : SmoothRep.{u,u} M) : I.obj X ⟶ I.obj X :=
  I.map (η.app X) ≫ ε.app (I.obj X)

def rightComposite (Y : SmoothRep.{u,u} G) : R.obj Y ⟶ R.obj Y :=
  η.app (R.obj Y) ≫ R.map (ε.app Y)

theorem leftNatural {X Y : SmoothRep.{u,u} M} (f : X ⟶ Y) :
    I.map f ≫ leftComposite I R η ε Y = leftComposite I R η ε X ≫ I.map f := by
  have h : f ≫ η.app Y = η.app X ≫ R.map (I.map f) := η.naturality f
  have k : I.map (R.map (I.map f)) ≫ ε.app (I.obj Y) = ε.app (I.obj X) ≫ I.map f :=
    ε.naturality (I.map f)
  unfold leftComposite
  rw [← CategoryTheory.Category.assoc, ← I.map_comp, h, I.map_comp,
    CategoryTheory.Category.assoc, k, CategoryTheory.Category.assoc]

theorem rightNatural {X Y : SmoothRep.{u,u} G} (f : X ⟶ Y) :
    R.map f ≫ rightComposite I R η ε Y = rightComposite I R η ε X ≫ R.map f := by
  have h : R.map f ≫ η.app (R.obj Y) = η.app (R.obj X) ≫ R.map (I.map (R.map f)) :=
    η.naturality (R.map f)
  have k : I.map (R.map f) ≫ ε.app Y = ε.app X ≫ f := ε.naturality f
  unfold rightComposite
  rw [← CategoryTheory.Category.assoc, h, CategoryTheory.Category.assoc,
    ← R.map_comp, k, R.map_comp, CategoryTheory.Category.assoc]

variable [IsTopologicalGroup M] [IsTopologicalGroup G]

/-- No finite dimension assumption on any fixed space or smooth dual. -/
def secondAdjunction (hI : Coset.Generated I) (hR : Coset.Generated R)
    (left : ∀ K : Coset.Level M,
      leftComposite I R η ε (Coset.generator K.val) = 𝟙 _)
    (right : ∀ K : Coset.Level G,
      rightComposite I R η ε (Coset.generator K.val) = 𝟙 _) :
    CategoryTheory.Adjunction I R where
  unit := η
  counit := ε
  left_triangle_components := Coset.detectEnd I hI _ (leftNatural I R η ε) left
  right_triangle_components := Coset.detectEnd R hR _ (rightNatural I R η ε) right

end LanglandsBCLocal
end

end LanglandsBCKit.LocalInterfaces
