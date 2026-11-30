import Lib.General.Geometry.FrameModelCoefficients
import Lib.Shimura.AbelianScheme.ProjectiveCMModelSpread

/-! # Spreading the parallelogram law on the specified projective line

The law on all test schemes is one isomorphism of two explicit line bundles on
the square. Spreading its frame over finite coefficients makes its specialization
available on exactly the group on which the order and the projective coordinates spread.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace New.ModelDescent

/-- Transport the parallelogram identity to all test points after scalar extension. -/
theorem parallelogram_base_change {S T : Scheme.{0}} {b : T ⟶ S} {O : Type} [Ring O]
    {X : Over T} {A : Over S} [AddObj X] [ModuleObj O X] [AddObj A] [ModuleObj O A]
    {p : (Over.map b).obj X ⟶ A} (h : IsGroupBaseChange (R := O) _ p)
    {c : Pic A.left} (law : c.ParallelogramLaw) : (c.pull p.left).ParallelogramLaw (A := X) := by
  intro Y x y
  have eval (z : Y ⟶ X) : (c.pull p.left).atPoint (A := X) z = c.atPoint (A := A) (h.pointEquiv z) :=
    (Pic.pull_comp p.left z.left c).symm
  simpa only [eval, map_zero, map_add, map_sub] using law (h.pointEquiv x) (h.pointEquiv y)

private def plusBundle {S : Scheme.{0}} {A : Over S} [AddObj A] {ι : Type} (N : LineBundle A.left ι) :=
  (((N.pull (fst A A + snd A A).left).mul (N.pull (fst A A - snd A A).left)).mul
    ((N.pull (0 : A ⊗ A ⟶ A).left).pow 2))

private def sidesBundle {S : Scheme.{0}} {A : Over S} [AddObj A] {ι : Type} (N : LineBundle A.left ι) :=
  ((N.pull (fst A A).left).mul (N.pull (snd A A).left)).pow 2

private theorem eval_square {S : Scheme.{0}} {A Y : Over S} [AddObj A] {ι : Type}
    (N : LineBundle A.left ι) (t : Y ⟶ A ⊗ A) :
    ((plusBundle N).pull t.left).picClass = ((sidesBundle N).pull t.left).picClass ↔
      let x := t ≫ fst A A
      let y := t ≫ snd A A
      N.picClass.atPoint (x + y) + N.picClass.atPoint (x - y) + 2 • N.picClass.atPoint (0 : Y ⟶ A) =
        2 • (N.picClass.atPoint x + N.picClass.atPoint y) := by
  simp only [← Pic.pull_picClass, plusBundle, sidesBundle, LineBundle.picClass_mul, LineBundle.picClass_pow,
    map_add, map_nsmul, ← Pic.pull_comp, Pic.atPoint, ← Over.comp_left, comp_add, AddGrpObj.comp_sub, comp_zero]

/-- On one finite-type ring the specified embedding and the whole order action
descend, together with the parallelogram law of that very embedding. -/
theorem exists_projective_parallelogram_order_spread {C O J ι : Type} [CommRing C] [CommRing O]
    [Fintype J] [Finite ι] (basis : Module.Basis J ℤ O)
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle X.left ι) (hL : L.IsProjEmbedding X.hom) (par : L.picClass.ParallelogramLaw) :
    ∃ (D : Subring C) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D)))
      (_ : IsAbelianScheme A) (_ : ModuleObj O A)
      (p : (Over.map (specMap D.subtype)).obj X ⟶ A) (N : LineBundle A.left ι),
      IsGroupBaseChange (R := O) _ p ∧ N.IsProjEmbedding A.hom ∧ N.pull p.left = L ∧
        N.picClass.ParallelogramLaw := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨D, _, A, _, _, π, N, hπ, emb, rfl⟩ := exists_projective_order_spread basis X L hL
  let Q := A ⊗ A
  let b := specMap D.subtype
  let Y := (Over.pullback b).obj Q
  let t := (Over.mapPullbackAdj b).counit.app Q
  have eval {W : Over (Spec (.of C))} (z : W ⟶ X) :
      (N.pull π.left).picClass.atPoint (A := X) z = N.picClass.atPoint (A := A) (hπ.pointEquiv z) :=
        (Pic.pull_comp π.left z.left N.picClass).symm
  have compare (x y : (Over.map b).obj Y ⟶ A) :
      N.picClass.atPoint (x + y) + N.picClass.atPoint (x - y) + 2 • N.picClass.atPoint (0 : (Over.map b).obj Y ⟶ A) =
        2 • (N.picClass.atPoint x + N.picClass.atPoint y) := by
    obtain ⟨x, rfl⟩ := hπ.pointEquiv.surjective x
    obtain ⟨y, rfl⟩ := hπ.pointEquiv.surjective y
    simpa only [eval, map_add, map_sub, map_zero] using par x y
  obtain ⟨f, hf⟩ := LineBundle.picClass_eq_iff.mp ((eval_square N t).mpr (compare _ _))
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
  have : LocallyOfFiniteType Q.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst A.hom A.hom ≫ A.hom))
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
  have : IsNoetherian Q.left := {}
  have : Flat Q.hom := inferInstanceAs (Flat (pullback.fst A.hom A.hom ≫ A.hom))
  obtain ⟨R, fg, g, frame, _⟩ := exists_frame_coefficients Q.hom ((plusBundle N).mul (sidesBundle N).inv)
    Y.hom t.left (IsPullback.of_hasPullback Q.hom b) f hf
  let δ := specMap (algebraMap D R)
  let B := (Over.pullback δ).obj A
  let q := (Over.mapPullbackAdj δ).counit.app A
  have hq := Variety.isGroupBaseChange_counit (O := O) (A := A) δ
  obtain ⟨p, hp, fac⟩ := factor_linear_base_change (specMap R.val.toRingHom) δ (spMap_comp_eq R.val.comp_algebraMap) hπ
  have : Algebra.FiniteType ℤ R := (inferInstance : Algebra.FiniteType ℤ D).trans
    ((Subalgebra.fg_iff_finiteType R).mp fg)
  refine ⟨R.toSubring, inferInstanceAs (Algebra.FiniteType ℤ R), B, inferInstance, inferInstance, p, N.pull q.left,
    hp, emb.of_isPullback hq.isPullback, ?_, ?_⟩
  · rw [← LineBundle.pull_comp, ← fac]; rfl
  · intro W x y
    let w := lift (hq.pointEquiv x) (hq.pointEquiv y)
    let l := pullback.lift w.left W.hom (show w.left ≫ Q.hom = W.hom ≫ δ from w.w)
    have proj : l ≫ pullback.fst Q.hom δ = w.left := pullback.lift_fst ..
    have eqn : ((plusBundle N).pull (pullback.fst Q.hom δ)).picClass =
        ((sidesBundle N).pull (pullback.fst Q.hom δ)).picClass := LineBundle.picClass_eq_iff.mpr ⟨g, frame⟩
    have onW := congrArg (Pic.pull l) eqn
    simp only [← Pic.pull_picClass, ← Pic.pull_comp, proj] at onW
    have vals := (eval_square N w).mp onW
    have ev (z : W ⟶ B) : (N.pull q.left).picClass.atPoint (A := B) z = N.picClass.atPoint (A := A) (hq.pointEquiv z) :=
      (Pic.pull_comp q.left z.left N.picClass).symm
    simpa only [ev, map_add, map_sub, map_zero, w, lift_fst, lift_snd] using vals

end New.ModelDescent
