import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.AbelianHeart
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.OpenProperSix
import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Schur


noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Category ZeroObject
open LFInfra.StratifiedSixFunctors.SixFunctors
namespace LFInfra.StratifiedSixFunctors.PerverseIC

section
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

lemma leIso (t : TStructure C) {A B : C} {n : ℤ} (e : A ≅ B) (h : t.IsLE A n) :
    t.IsLE B n := t.isLE_of_iso e n

lemma geIso (t : TStructure C) {A B : C} {n : ℤ} (e : A ≅ B) (h : t.IsGE A n) :
    t.IsGE B n := t.isGE_of_iso e n

/-- A local system on a smooth d-dimensional stratum is placed in degree -d. -/
def reindex (t : TStructure C) (d : ℤ) : TStructure C where
  le n := t.le (n - d)
  ge n := t.ge (n - d)
  le_shift _ _ _ h := t.le_shift _ _ _ (by lia)
  ge_shift _ _ _ h := t.ge_shift _ _ _ (by lia)
  zero' _ _ f h k := t.zero_of_isLE_of_isGE f (0 - d) (1 - d) (by lia) ⟨h⟩ ⟨k⟩
  le_zero_le K h :=
    have : t.IsLE K (0 - d) := ⟨h⟩
    (t.isLE_of_le K (0 - d) (1 - d)).le
  ge_one_le K h :=
    have : t.IsGE K (1 - d) := ⟨h⟩
    (t.isGE_of_ge K (0 - d) (1 - d)).ge
  exists_triangle_zero_one K := t.exists_triangle K (0 - d) (1 - d) (by lia)

/-- The fibre of the adjoint of the upper projection restricts to the lower truncation. -/
lemma cut {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]
    (a : F ⊣ G) (hc : IsIso a.counit) (t : TStructure D) [IsTriangulated D]
    {A K : C} {f : A ⟶ K} {h : G.obj ((t.truncGE 1).obj (F.obj K)) ⟶ A⟦(1 : ℤ)⟧}
    (T : Triangle.mk f ((a.homEquiv K _) ((t.truncGEπ 1).app (F.obj K))) h ∈
      distTriang C) : t.IsLE (F.obj A) 0 := by
  let B := (t.truncGE 1).obj (F.obj K)
  have P := F.map_distinguished _ T
  have Q := t.triangleLEGE_distinguished 0 1 rfl (F.obj K)
  have eq := (a.homEquiv K B).symm_apply_apply ((t.truncGEπ 1).app (F.obj K))
  obtain ⟨l, e, d⟩ := complete_distinguished_triangle_morphism₁ _ _ P Q
    (𝟙 (F.obj K)) (a.counit.app B) (eq.trans (id_comp _).symm)
  have : IsIso l := isIso₁_of_isIso₂₃
    ⟨l, 𝟙 (F.obj K), a.counit.app B, e, eq.trans (id_comp _).symm, d⟩ P Q
      (show IsIso (𝟙 (F.obj K)) by infer_instance) (show IsIso (a.counit.app B) by infer_instance)
  exact leIso t (asIso l).symm (show t.IsLE ((t.truncLE 0).obj (F.obj K)) 0 by infer_instance)

abbrev H (t : TStructure C) := t.heart.FullSubcategory
local instance instHasHeartFullSubcategory (t : TStructure C) : t.Heart (H t) := TStructure.hasHeartFullSubcategory t

scoped instance ab (t : TStructure C) [IsTriangulated C] : Abelian (H t) :=
  HeartTheory.abelianHeart t (H t)

scoped instance heartLE (t : TStructure C) (A : H t) : t.IsLE A.obj 0 := ⟨A.property.1⟩
scoped instance heartGE (t : TStructure C) (A : H t) : t.IsGE A.obj 0 := ⟨A.property.2⟩
lemma onStratum (t : TStructure C) (d : ℤ) (K : H t) :
    (reindex t d).heart (K.obj⟦d⟧) :=
  ⟨(t.isLE_shift K.obj 0 d (0 - d)).le, (t.isGE_shift K.obj 0 d (0 - d)).ge⟩
end

open scoped LFInfra.StratifiedSixFunctors.PerverseIC

variable {U X Z : Type*} [Category* U] [Category* X] [Category* Z]
  [Preadditive U] [Preadditive X] [Preadditive Z]
  [HasZeroObject U] [HasZeroObject X] [HasZeroObject Z]
  [HasShift U ℤ] [HasShift X ℤ] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [∀ n : ℤ, (shiftFunctor X n).Additive]
  [∀ n : ℤ, (shiftFunctor Z n).Additive]
  [Pretriangulated U] [Pretriangulated X] [Pretriangulated Z]
  [IsTriangulated U] [IsTriangulated X] [IsTriangulated Z]
  (r : Recollement U X Z) (u : TStructure U) (z : TStructure Z)
  [r.jStar.CommShift ℤ] [r.jStar.IsTriangulated] [r.iStar.CommShift ℤ]
  [r.iStar.IsTriangulated] [r.iBang.CommShift ℤ] [r.iBang.IsTriangulated]

def upper (n : ℤ) (K : X) : Prop := u.IsLE (r.jStar.obj K) n ∧ z.IsLE (r.iStar.obj K) n
def lower (n : ℤ) (K : X) : Prop := u.IsGE (r.jStar.obj K) n ∧ z.IsGE (r.iBang.obj K) n

omit [IsTriangulated U] [IsTriangulated Z] [r.iStar.IsTriangulated] [r.iStar.CommShift ℤ]
  [r.jStar.IsTriangulated] [r.jStar.CommShift ℤ] [r.iBang.IsTriangulated] [r.iBang.CommShift ℤ] in
lemma orth {A B : X} (f : A ⟶ B) (ha : upper r u z 0 A) (hb : lower r u z 1 B) :
    f = 0 := by
  obtain ⟨a, b⟩ := ha
  obtain ⟨c, d⟩ := hb
  have h : r.jl.counit.app A ≫ f = 0 := by
    apply (r.jl.homEquiv (r.jStar.obj A) B).injective
    exact u.zero _ 0 1 |>.trans (u.zero _ 0 1).symm
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (r.left A) f h
  have e : g = 0 := by
    apply (r.ir.homEquiv (r.iStar.obj A) B).injective
    exact (z.zero _ 0 1).trans (z.zero _ 0 1).symm
  rw [hg, e, comp_zero]

/-- BBD 1.4.10. First remove the open positive part, then the closed positive part. -/
lemma truncate (K : X) : ∃ (A B : X) (_ : upper r u z 0 A) (_ : lower r u z 1 B)
    (f : A ⟶ K) (g : K ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang X := by
  let V := (u.truncGE 1).obj (r.jStar.obj K)
  obtain ⟨Y, a, b, t⟩ := distinguished_cocone_triangle₁
    ((r.jr.homEquiv K V) ((u.truncGEπ 1).app (r.jStar.obj K)))
  let W := (z.truncGE 1).obj (r.iStar.obj Y)
  obtain ⟨A, c, d, s⟩ := distinguished_cocone_triangle₁
    ((r.il.homEquiv Y W) ((z.truncGEπ 1).app (r.iStar.obj Y)))
  obtain ⟨B, g, h, q⟩ := distinguished_cocone_triangle (c ≫ a)
  have o := someOctahedron rfl s t q
  have : u.IsLE (r.jStar.obj Y) 0 := cut r.jr r.openCounit u t
  have : IsIso (r.jStar.map c) :=
    (Triangle.isZero₃_iff_isIso₁ _ (r.jStar.map_distinguished _ s)).mp (r.ji W)
  exact ⟨A, B, ⟨u.isLE_of_iso (asIso (r.jStar.map c)).symm 0, cut r.il r.closedCounit z s⟩,
    ⟨u.isGE₂ _ (r.jStar.map_distinguished _ o.mem) 1 (u.isGE_of_isZero (r.ji W) 1)
      (geIso u (r.jRight.app V).symm (u.isGE_truncGE_obj _ 1 1)),
     z.isGE₂ _ (r.iBang.map_distinguished _ o.mem) 1 (geIso z (r.iRight.app W).symm (z.isGE_truncGE_obj _ 1 1))
      (z.isGE_of_isZero (r.ijRight V) 1)⟩, _, g, h, q⟩

def glue : TStructure X where
  le n := upper r u z n
  ge n := lower r u z n
  le_isClosedUnderIsomorphisms n := ⟨by
    rintro A B e ⟨a,b⟩
    exact ⟨u.isLE_of_iso (r.jStar.mapIso e) n, z.isLE_of_iso (r.iStar.mapIso e) n⟩⟩
  ge_isClosedUnderIsomorphisms n := ⟨by
    rintro A B e ⟨a,b⟩
    exact ⟨u.isGE_of_iso (r.jStar.mapIso e) n, z.isGE_of_iso (r.iBang.mapIso e) n⟩⟩
  le_shift n a m h K := by
    rintro ⟨l,p⟩
    have hu := u.isLE_shift (r.jStar.obj K) n a m h
    have hz := z.isLE_shift (r.iStar.obj K) n a m h
    exact ⟨leIso u ((r.jStar.commShiftIso a).app K).symm hu,
      leIso z ((r.iStar.commShiftIso a).app K).symm hz⟩
  ge_shift n a m h K := by
    rintro ⟨l,p⟩
    have hu := u.isGE_shift (r.jStar.obj K) n a m h
    have hz := z.isGE_shift (r.iBang.obj K) n a m h
    exact ⟨geIso u ((r.jStar.commShiftIso a).app K).symm hu,
      geIso z ((r.iBang.commShiftIso a).app K).symm hz⟩
  zero' _ _ := orth r u z
  le_zero_le K := by
    rintro ⟨l,p⟩
    exact ⟨u.isLE_of_le _ 0 1, z.isLE_of_le _ 0 1⟩
  ge_one_le K := by
    rintro ⟨l,p⟩
    exact ⟨u.isGE_of_ge _ 0 1, z.isGE_of_ge _ 0 1⟩
  exists_triangle_zero_one := truncate r u z

scoped instance jExact : r.jStar.TExact (glue r u z) u where
  rightTExact := Functor.RightTExact.mk _ _ _ fun _ h => h.le.1
  leftTExact := Functor.LeftTExact.mk _ _ _ fun _ h => h.ge.1

scoped instance iStarExact : r.iStar.RightTExact (glue r u z) z :=
  Functor.RightTExact.mk _ _ _ fun _ h => h.le.2

scoped instance iBangExact : r.iBang.LeftTExact (glue r u z) z :=
  Functor.LeftTExact.mk _ _ _ fun _ h => h.ge.2

scoped instance jBangExact [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] :
    r.jBang.RightTExact u (glue r u z) :=
  Functor.RightTExact.mk _ _ _ fun L h => ⟨leIso u (r.jLeft.app L).symm h, z.isLE_of_isZero (r.ij L) _⟩

scoped instance jPushExact [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] :
    r.jPush.LeftTExact u (glue r u z) :=
  Functor.LeftTExact.mk _ _ _ fun L h => ⟨geIso u (r.jRight.app L).symm h, z.isGE_of_isZero (r.ijRight L) _⟩

variable [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated]
scoped instance iExact : r.iPush.TExact z (glue r u z) where
  rightTExact := Functor.RightTExact.mk _ _ _ fun L h =>
    ⟨u.isLE_of_isZero (r.ji L) 0, leIso z (r.iLeft.app L).symm h⟩
  leftTExact := Functor.LeftTExact.mk _ _ _ fun L h =>
    ⟨u.isGE_of_isZero (r.ji L) 0, geIso z (r.iRight.app L).symm h⟩

section
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (s : TStructure C) (t : TStructure D)
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

def onH [F.TExact s t] : H s ⥤ H t :=
  t.heart.lift (s.heart.ι ⋙ F) fun A => (t.mem_heart_iff _).mpr
    ⟨F.isLE_obj s t A.obj 0, F.isGE_obj s t A.obj 0⟩

scoped instance onHZero [F.TExact s t] : (onH s t F).PreservesZeroMorphisms where
  map_zero X Y := t.heart.ι.map_injective (F.map_zero X.obj Y.obj)

variable [IsTriangulated D]

/-- For a right t-exact functor, H⁰ on the heart only needs the lower cutoff. -/
def leftObj [F.RightTExact s t] (A : H s) : H t :=
  have := F.isLE_obj s t A.obj 0
  ⟨(t.truncGE 0).obj (F.obj A.obj), (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩

def rightObj [F.LeftTExact s t] (A : H s) : H t :=
  have := F.isGE_obj s t A.obj 0
  ⟨(t.truncLE 0).obj (F.obj A.obj), (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩

variable {F} {G : D ⥤ C} [G.CommShift ℤ] [G.IsTriangulated] [G.TExact t s]
section
variable [F.RightTExact s t] (a : F ⊣ G)
def leftEquiv (A : H s) (B : H t) :
    (leftObj s t F A ⟶ B) ≃ (A ⟶ (onH t s G).obj B) where
  toFun f := ObjectProperty.homMk (a.homEquiv A.obj B.obj
    ((t.truncGEπ 0).app (F.obj A.obj) ≫ f.hom))
  invFun f := ObjectProperty.homMk (t.descTruncGE ((a.homEquiv A.obj B.obj).symm f.hom) 0)
  left_inv f := by
    apply t.heart.ι.map_injective
    change t.descTruncGE ((a.homEquiv A.obj B.obj).symm (a.homEquiv A.obj B.obj
      ((t.truncGEπ 0).app (F.obj A.obj) ≫ f.hom))) 0 = f.hom
    rw [Equiv.symm_apply_apply]
    exact t.from_truncGE_obj_ext (t.π_descTruncGE _ 0)
  right_inv f := by
    apply s.heart.ι.map_injective
    change a.homEquiv A.obj B.obj (_ ≫ t.descTruncGE ((a.homEquiv A.obj B.obj).symm f.hom) 0) = _
    rw [t.π_descTruncGE]
    exact (a.homEquiv A.obj B.obj).apply_symm_apply f.hom

lemma leftNat (A : H s) (B B' : H t) (g : B ⟶ B') (h : leftObj s t F A ⟶ B) :
    leftEquiv s t a A B' (h ≫ g) = leftEquiv s t a A B h ≫ (onH t s G).map g := by
  apply s.heart.ι.map_injective
  exact (congrArg (a.homEquiv A.obj B'.obj)
    (assoc ((t.truncGEπ 0).app (F.obj A.obj)) h.hom g.hom).symm).trans
    (a.homEquiv_naturality_right _ _)

def pLeft := Adjunction.leftAdjointOfEquiv (leftEquiv s t a) (leftNat s t a)
def adjL : pLeft s t a ⊣ onH t s G :=
  Adjunction.adjunctionOfEquivLeft (leftEquiv s t a) (leftNat s t a)
end

section
variable [F.LeftTExact s t] (a : G ⊣ F)
def rightEquiv (B : H t) (A : H s) :
    ((onH t s G).obj B ⟶ A) ≃ (B ⟶ rightObj s t F A) where
  toFun f := ObjectProperty.homMk (t.liftTruncLE (a.homEquiv B.obj A.obj f.hom) 0)
  invFun f := ObjectProperty.homMk ((a.homEquiv B.obj A.obj).symm
    (f.hom ≫ (t.truncLEι 0).app (F.obj A.obj)))
  left_inv f := by
    apply s.heart.ι.map_injective
    change (a.homEquiv B.obj A.obj).symm (t.liftTruncLE (a.homEquiv B.obj A.obj f.hom) 0 ≫ _) = _
    rw [t.liftTruncLE_ι]
    exact (a.homEquiv B.obj A.obj).symm_apply_apply f.hom
  right_inv f := by
    apply t.heart.ι.map_injective
    change t.liftTruncLE (a.homEquiv B.obj A.obj ((a.homEquiv B.obj A.obj).symm
      (f.hom ≫ (t.truncLEι 0).app (F.obj A.obj)))) 0 = f.hom
    rw [Equiv.apply_symm_apply]
    exact t.to_truncLE_obj_ext (t.liftTruncLE_ι _ 0)

lemma rightNat (B' B : H t) (A : H s) (f : B' ⟶ B) (g : (onH t s G).obj B ⟶ A) :
    rightEquiv s t a B' A ((onH t s G).map f ≫ g) = f ≫ rightEquiv s t a B A g := by
  apply t.heart.ι.map_injective
  change t.liftTruncLE (a.homEquiv B'.obj A.obj (G.map f.hom ≫ g.hom)) 0 =
    f.hom ≫ t.liftTruncLE (a.homEquiv B.obj A.obj g.hom) 0
  apply t.to_truncLE_obj_ext
  rw [assoc, t.liftTruncLE_ι, t.liftTruncLE_ι]
  exact a.homEquiv_naturality_left f.hom g.hom

def pRight := Adjunction.rightAdjointOfEquiv (rightEquiv s t a) (rightNat s t a)
def adjR : onH t s G ⊣ pRight s t a :=
  Adjunction.adjunctionOfEquivRight (rightEquiv s t a) (rightNat s t a)
end
end

open scoped LFInfra.StratifiedSixFunctors.PerverseIC

abbrev I := onH z (glue r u z) r.iPush
abbrev J := onH (glue r u z) u r.jStar

scoped instance iFull : (I r u z).Full := by
  let := r.closedUnit
  let := r.ir.fullyFaithfulLOfIsIsoUnit.full
  unfold I onH
  infer_instance

scoped instance iFaithful : (I r u z).Faithful := by
  let := r.closedUnit
  let := r.ir.fullyFaithfulLOfIsIsoUnit.faithful
  unfold I onH
  infer_instance

scoped instance iLeftAdj : (I r u z).IsLeftAdjoint := (adjR (glue r u z) z r.ir).isLeftAdjoint
scoped instance iRightAdj : (I r u z).IsRightAdjoint := (adjL (glue r u z) z r.il).isRightAdjoint

variable [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated]

scoped instance jLeftAdj : (J r u z).IsLeftAdjoint := (adjR u (glue r u z) r.jr).isLeftAdjoint
scoped instance jRightAdj : (J r u z).IsRightAdjoint := (adjL u (glue r u z) r.jl).isRightAdjoint

section
variable {C : Type*} [Category* C]
  [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  (t : TStructure C) (T : Triangle C) (h : T ∈ distTriang C)
include h

lemma isoProjection (p : t.IsLE T.obj₁ (-1)) (q : t.IsGE T.obj₂ 0) (w : t.IsGE T.obj₃ 0) :
    IsIso T.mor₂ := by
  have := t.isGE_shift T.obj₃ 0 (-1) 1
  have : t.IsGE T.obj₁ 0 := t.isGE₂ _ (inv_rot_of_distTriang _ h) 0
    (t.isGE_of_ge (T.obj₃⟦(-1 : ℤ)⟧) 0 1) q
  exact (T.isZero₁_iff_isIso₂ h).mp ((IsZero.iff_id_eq_zero _).mpr (t.zero _ (-1) 0))

lemma isoInclusion (p : t.IsLE T.obj₁ 0) (q : t.IsLE T.obj₂ 0) (w : t.IsGE T.obj₃ 1) :
    IsIso T.mor₁ := by
  have := t.isLE_shift T.obj₁ 0 1 (-1)
  have : t.IsLE T.obj₃ 0 := t.isLE₂ _ (rot_of_distTriang _ h) 0 q (t.isLE_of_le (T.obj₁⟦(1 : ℤ)⟧) (-1) 0)
  exact (T.isZero₃_iff_isIso₁ h).mp ((IsZero.iff_id_eq_zero _).mpr (t.zero _ 0 1))
end

abbrev jl := adjL u (glue r u z) r.jl
abbrev jr := adjR u (glue r u z) r.jr

scoped instance unitIso (A : H u) : IsIso ((jl r u z).unit.app A) := by
  let t := glue r u z
  let K := r.jBang.obj A.obj
  have h : IsIso (r.jStar.map ((t.truncGEπ 0).app K)) :=
    isoProjection u _ (r.jStar.map_distinguished _ (t.triangleLEGE_distinguished (-1) 0 (by lia) K))
      (r.jStar.isLE_obj t u ((t.truncLE (-1)).obj K) (-1))
      (geIso u (r.jLeft.app A.obj).symm (heartGE u A))
      (r.jStar.isGE_obj t u ((t.truncGE 0).obj K) 0)
  have := r.openUnit
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ u.heart.ι ?_ inferInstance
  change IsIso ((r.jl.homEquiv A.obj ((t.truncGE 0).obj K))
    ((t.truncGEπ 0).app K ≫ 𝟙 _))
  rw [comp_id, Adjunction.homEquiv_apply]
  infer_instance

scoped instance counitIso (A : H u) : IsIso ((jr r u z).counit.app A) := by
  let t := glue r u z
  let K := r.jPush.obj A.obj
  have h : IsIso (r.jStar.map ((t.truncLEι 0).app K)) :=
    isoInclusion u _ (r.jStar.map_distinguished _ (t.triangleLEGE_distinguished 0 1 rfl K))
      (r.jStar.isLE_obj t u ((t.truncLE 0).obj K) 0)
      (leIso u (r.jRight.app A.obj).symm (heartLE u A))
      (r.jStar.isGE_obj t u ((t.truncGE 1).obj K) 1)
  have := r.openCounit
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ u.heart.ι ?_ inferInstance
  change IsIso ((r.jr.homEquiv ((t.truncLE 0).obj K) A.obj).symm
    (𝟙 _ ≫ (t.truncLEι 0).app K))
  rw [id_comp, Adjunction.homEquiv_symm_apply]
  infer_instance

omit [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated] in
theorem closedExact : PreservesFiniteLimits (I r u z) ∧ PreservesFiniteColimits (I r u z) :=
  ⟨inferInstance, inferInstance⟩
omit [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated] in
theorem openExact : PreservesFiniteLimits (J r u z) ∧ PreservesFiniteColimits (J r u z) :=
  ⟨inferInstance, inferInstance⟩

end LFInfra.StratifiedSixFunctors.PerverseIC

namespace LFInfra.StratifiedSixFunctors.Six
open LFInfra.StratifiedSixFunctors.PerverseIC
variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)
/-- The perverse t-structure is a choice on one category, never a global instance. -/
abbrev Perverse := PerverseIC.H t

theorem amplitude (A : Perverse t) : t.IsLE A.obj 0 ∧ t.IsGE A.obj 0 :=
  ⟨PerverseIC.heartLE _ A,PerverseIC.heartGE _ A⟩

end LFInfra.StratifiedSixFunctors.Six
