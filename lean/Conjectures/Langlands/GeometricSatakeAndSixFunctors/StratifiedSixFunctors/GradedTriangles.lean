import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedFill


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
open scoped LFInfra.StratifiedSixFunctors.Graded

open ZeroObject
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem zero_at (z : (0 : Space k Λ).V) : z = 0 := by
  have e : 𝟙 ((0 : Space k Λ).V) = 0 := congrArg arrow (id_zero (C := Space k Λ))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) z

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance triangles : Pretriangulated (Space k Λ) where
  distinguishedTriangles := {T | Triangle T.mor₁ T.mor₂ T.mor₃}
  isomorphic_distinguished T h U e := by
    let a := (plain k Λ).mapIso (Pretriangulated.Triangle.π₁.mapIso e)
    let b := (plain k Λ).mapIso (Pretriangulated.Triangle.π₂.mapIso e)
    let c := (plain k Λ).mapIso (Pretriangulated.Triangle.π₃.mapIso e)
    have l := congrArg arrow e.hom.comm₁
    have r := congrArg arrow e.hom.comm₂
    have s := congrArg arrow e.hom.comm₃
    change Triangle T.mor₁ T.mor₂ T.mor₃ at h
    exact ⟨Periodic.transport h.fv a b c l r,Periodic.transport h.vw b c a r s,
      Periodic.transport h.wf c a b s l⟩
  contractible_distinguished X := Periodic.trivialCycle (zero_at (k := k) (Λ := Λ))
  distinguished_cocone_triangle f := cone f
  rotate_distinguished_triangle T :=
    Periodic.rotate (f := arrow T.mor₁) (v := arrow T.mor₂) (w := next T.mor₃)
  complete_distinguished_triangle_morphism T U h i a b e :=
    ⟨complete T.mor₂ T.mor₃ U.mor₂ U.mor₃ a b,faces h i a b e⟩

open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance triangulated : IsTriangulated (Space k Λ) where
  octahedron_axiom {X Y A Z P Q f u g} e {v w} h {s t} l {r d} j := by
    subst g
    change Triangle f v w at h
    change Triangle u s t at l
    change Triangle (f ≫ u) r d at j
    let m := complete v w r d (𝟙 _) u
    let n := complete r d s t f (𝟙 _)
    have a := faces h j (𝟙 _) u (Category.id_comp _).symm
    have b := faces j l f (𝟙 _) (Category.comp_id _)
    refine ⟨⟨m,n,a.1,a.2.symm.trans (Category.comp_id _),b.1.trans (Category.id_comp _),b.2,?_⟩⟩
    exact Periodic.oct h l j (arrow m) (arrow n)
      (Periodic.applyEq (congrArg arrow a.1)) (Periodic.applyEq (congrArg arrow a.2.symm))
      (Periodic.applyEq (congrArg arrow b.1)) (Periodic.applyEq (congrArg arrow b.2.symm))
      (cancel_faces h j l (a := 𝟙 _) (b := u) (c := f) (d := 𝟙 _)
        (Category.id_comp _).symm (Category.comp_id _) (Category.id_comp _) (Category.comp_id _))
end Graded

end LFInfra.StratifiedSixFunctors
end
