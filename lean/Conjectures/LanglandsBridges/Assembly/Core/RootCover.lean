import Conjectures.LanglandsBridges.BridgeKummerCoverGluing

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Conjectures.LanglandsBridges
noncomputable section
namespace LiuRoot
variable {X T Y Z : Scheme.{0}} {I : Type} {U : I → X.Opens}

structure Square (U : I → X.Opens) where
  a : ∀ i, Γ(X, U i)
  d : ∀ i j, Γ(X, U i ⊓ U j)
  cover : (⨆ i, U i) = ⊤
  units : ∀ i, IsUnit (2 : Γ(X, U i)) ∧ IsUnit (a i)
  transition : ∀ i j, IsUnit (d i j) ∧
    X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (a i) =
    d i j ^ 2 * X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (a j)
  cocycle : ∀ i j k (V : X.Opens) (h : V ≤ U i ⊓ U j) (l : V ≤ U j ⊓ U k) (m : V ≤ U i ⊓ U k),
    X.presheaf.map (homOfLE h).op (d i j) * X.presheaf.map (homOfLE l).op (d j k) =
      X.presheaf.map (homOfLE m).op (d i k)

variable (D : Square U)

structure Root (f : T ⟶ X) where
  x : ∀ i, Γ(T, f ⁻¹ᵁ U i)
  sq : ∀ i, x i ^ 2 = f.app _ (D.a i)
  glue : ∀ i j,
    T.presheaf.map (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U i from fun _ h => h.1)).op (x i) =
    f.app _ (D.d i j) *
      T.presheaf.map (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U j from fun _ h => h.2)).op (x j)

variable {D}
def Over {p : Y ⟶ X} {f : T ⟶ X} (x : Root D p) (u : T ⟶ Y) (y : Root D f) : Prop :=
  u ≫ p = f ∧ ∀ i, HEq (u.app _ (x.x i)) (y.x i)

theorem Over.trans {p : Y ⟶ X} {f : T ⟶ X} {g : Z ⟶ X}
    {x : Root D p} {y : Root D f} {z : Root D g} {u : T ⟶ Y} {v : Z ⟶ T}
    (a : Over x u y) (b : Over y v z) : Over x (v ≫ u) z := by
  obtain ⟨rfl,h⟩ := a
  obtain ⟨rfl,l⟩ := b
  refine ⟨Category.assoc _ _ _,fun i => ?_⟩
  have e : u.app _ (x.x i) = y.x i := eq_of_heq (h i)
  have eq : (v ≫ u).app _ (x.x i) = v.app _ (u.app _ (x.x i)) := rfl
  rw [eq,e]
  exact l i

def Universal {p : Y ⟶ X} (x : Root D p) : Prop :=
  ∀ (T : Scheme.{0}) (f : T ⟶ X) (y : Root D f), ∃! u : T ⟶ Y, Over x u y

theorem represent (D : Square U) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (x : Root D p), IsFinite p ∧ Etale p ∧ Universal x := by
  obtain ⟨Y,p,t,hf,he,⟨ht,hg⟩,h⟩ := BridgeKummerCoverGluing X I U D.a D.d
    D.cover D.units D.transition D.cocycle
  exact ⟨Y,p,⟨t,ht,hg⟩,hf,he,fun T f y => h T f y.x ⟨y.sq,y.glue⟩⟩
end LiuRoot
#print axioms LiuRoot.represent
#print axioms LiuRoot.Over.trans
