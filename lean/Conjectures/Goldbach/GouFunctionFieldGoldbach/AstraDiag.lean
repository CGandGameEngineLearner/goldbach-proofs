import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Functor.Currying

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiag
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace AstraOrient
noncomputable section
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
theorem mapEq {F G : C ⥤ D} {X Y : C} (e : F ≅ G) {f g : X ⟶ Y}
    (h : F.map f = F.map g) : G.map f = G.map g := by
  apply (cancel_epi (e.hom.app _)).mp
  rw [← e.hom.naturality, ← e.hom.naturality, h]
theorem diagDetect (P : C ⥤ B) (R : B ⥤ C) (L : C ⥤ D) (Q : D ⥤ C) (T : D ⥤ D ⥤ D)
    {U V : D} (z : U ⟶ V) (hz : IsIso (Q.map z)) (I : C)
    (e : T.flip.obj (L.obj I) ≅ 𝟭 D)
    (a : L ⋙ T.obj U ⋙ Q ≅ 𝟭 C) (b : L ⋙ T.obj V ⋙ Q ≅ P ⋙ R)
    {X : C} {f g : X ⟶ I} (h : P.map f = P.map g) : f = g := by
  have hi : IsIso (Q.map ((T.map z).app (L.obj I))) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight e Q) z).2
      (inferInstanceAs (IsIso (Q.map z)))
  have hb : Q.map ((T.obj V).map (L.map f)) = Q.map ((T.obj V).map (L.map g)) :=
    mapEq b.symm (congrArg R.map h)
  apply mapEq a
  change Q.map ((T.obj U).map (L.map f)) = Q.map ((T.obj U).map (L.map g))
  apply (cancel_mono (Q.map ((T.map z).app (L.obj I)))).mp
  rw [← Q.map_comp, ← Q.map_comp, (T.map z).naturality, (T.map z).naturality, Q.map_comp,
    Q.map_comp, hb]
theorem sectionFull (P : C ⥤ B) (F : B ⥤ C) (e : F ⋙ P ≅ 𝟭 B)
    {X Y : C} {u v : B} (i : X ≅ F.obj u) (j : Y ≅ F.obj v)
    (m : P.obj X ⟶ P.obj Y) : ∃ f : X ⟶ Y, P.map f = m := by
  let g := P.map i.inv ≫ m ≫ P.map j.hom
  let k := (e.app u).inv ≫ g ≫ (e.app v).hom
  have hk : P.map (F.map k) = g := by
    apply (cancel_mono (e.hom.app v)).mp
    exact (e.hom.naturality k).trans (by simp [k])
  exact ⟨i.hom ≫ F.map k ≫ j.inv, by rw [P.map_comp, P.map_comp, hk]; simp [g]⟩
variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
theorem supportDetect (P : C ⥤ B) (T : Triangle C) (ht : T ∈ distTriang _)
    {Y : C} (z : Y ⟶ T.obj₂) (hz : IsIso (P.map z))
    (h : Function.Injective (P.map (X:=T.obj₁) (Y:=T.obj₂)))
    (full : Function.Surjective (P.map (X:=T.obj₁) (Y:=Y)))
    (hy : Subsingleton (Y ⟶ T.obj₃)) (hc : Subsingleton (T.obj₁⟦(1:ℤ)⟧ ⟶ T.obj₃)) :
    IsIso (P.map T.mor₁) := by
  obtain ⟨u,hu⟩ := T.coyoneda_exact₂ ht z (hy.elim _ _)
  obtain ⟨d,hd⟩ := full (P.map T.mor₁ ≫ inv (P.map z))
  have hz' : d ≫ z = T.mor₁ := h (by rw [P.map_comp, hd]; simp)
  have he : d ≫ u = 𝟙 _ := by
    apply sub_eq_zero.mp
    apply (shiftFunctor C (1:ℤ)).map_injective
    rw [Functor.map_zero]
    obtain ⟨r,hr⟩ := T.coyoneda_exact₁ ht ((d ≫ u - 𝟙 _)⟦(1:ℤ)⟧') (by
      rw [← Functor.map_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc, ← hu, hz',
        sub_self,Functor.map_zero])
    rw [hr,hc.elim r 0,zero_comp]
  exact ⟨⟨inv (P.map z) ≫ P.map u,by rw [← Category.assoc,← hd,← P.map_comp,he,P.map_id],
    by rw [Category.assoc,← P.map_comp,← hu,IsIso.inv_hom_id]⟩⟩



end
end AstraOrient

end
end
