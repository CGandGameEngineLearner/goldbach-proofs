import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ClosedDerived


noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Category ZeroObject
open LFInfra.StratifiedSixFunctors.SixFunctors
namespace LFInfra.StratifiedSixFunctors.PerverseIC
namespace Disk
/- Local diagram of nearby and vanishing cycles with trivial monodromy.
   Both appearances of the nearby space carry the same map. -/
variable {k : Type} [Field k]
structure Diagram (k : Type) [Field k] where
  near : ModuleCat k
  van : ModuleCat k
  can : near ⟶ van
  variation : van ⟶ near
  relation : can ≫ variation = 0

structure Map (A B : Diagram k) where
  n : A.near ⟶ B.near
  v : A.van ⟶ B.van
  c : A.can ≫ v = n ≫ B.can
  w : A.variation ≫ n = v ≫ B.variation

theorem Map.ext {A B : Diagram k} {f g : Map A B} (hn : f.n = g.n) (hv : f.v = g.v) : f = g := by
  cases f; cases g; cases hn; cases hv; rfl

scoped instance diagramCat : Category (Diagram k) where
  Hom := Map
  id A := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.n ≫ g.n, f.v ≫ g.v, by rw [← assoc, f.c, assoc, g.c, assoc],
    by rw [← assoc, f.w, assoc, g.w, assoc]⟩
  id_comp f := Map.ext (id_comp _) (id_comp _)
  comp_id f := Map.ext (comp_id _) (comp_id _)
  assoc _ _ _ := Map.ext (assoc ..) (assoc ..)

def nearby (k : Type) [Field k] : Diagram k ⥤ ModuleCat k where
  obj A := A.near
  map f := f.n

def vanishing (k : Type) [Field k] : Diagram k ⥤ ModuleCat k where
  obj A := A.van
  map f := f.v

variable (M : ModuleCat k)
abbrev shriek : Diagram k := ⟨M, M, 𝟙 _, 0, by simp⟩
abbrev direct : Diagram k := ⟨M, M, 0, 𝟙 _, by simp⟩
abbrev minimal : Diagram k := ⟨M, 0, 0, 0, by simp⟩
abbrev closed : Diagram k := ⟨0, M, 0, 0, by simp⟩

def fromShriek (A : Diagram k) : (shriek M ⟶ A) ≃ (M ⟶ A.near) where
  toFun f := f.n
  invFun f := ⟨f, f ≫ A.can, by simp [shriek], by simp [shriek, A.relation]⟩
  left_inv f := Map.ext rfl (f.c.symm.trans (id_comp _))
  right_inv _ := rfl

def toDirect (A : Diagram k) : (A ⟶ direct M) ≃ (A.near ⟶ M) where
  toFun f := f.n
  invFun f := ⟨f, A.variation ≫ f, by simp [direct, ← assoc, A.relation], by simp [direct]⟩
  left_inv f := Map.ext rfl (f.w.trans (comp_id _))
  right_inv _ := rfl

def comparison : shriek M ⟶ direct M := (fromShriek M _).symm (𝟙 M)
def quotientMap : shriek M ⟶ minimal M := (fromShriek M _).symm (𝟙 M)
def embedding : minimal M ⟶ direct M := (toDirect M _).symm (𝟙 M)
def boundary : closed M ⟶ shriek M := ⟨0, 𝟙 M, by simp [closed, shriek], by simp [closed, shriek]⟩

scoped instance embMono : Mono (embedding M) where
  right_cancellation _ _ e := Map.ext
    ((cancel_mono (𝟙 M)).mp (congrArg (fun f => (nearby k).map f) e))
    ((isZero_zero _).eq_of_tgt _ _)

scoped instance quotEpi : Epi (quotientMap M) where
  left_cancellation _ _ e := Map.ext
    ((cancel_epi (𝟙 M)).mp (congrArg (fun f => (nearby k).map f) e))
    ((isZero_zero _).eq_of_src _ _)

abbrev factor : MonoFactorisation (comparison M) where
  I := minimal M
  e := quotientMap M
  m := embedding M
  fac := (fromShriek M _).injective (id_comp (𝟙 M))

/-- A mono factor kills the entire vanishing component of the source. -/
lemma kills (P : MonoFactorisation (comparison M)) : P.e.v = 0 := by
  let g : closed M ⟶ shriek M := ⟨0, 0, by simp, by simp⟩
  have e : boundary M ≫ P.e = g ≫ P.e := by
    rw [← cancel_mono P.m, assoc, assoc, P.fac]
    apply (toDirect M _).injective
    exact rfl
  have eq : 𝟙 M ≫ P.e.v = (0 : M ⟶ M) ≫ P.e.v := congrArg (fun f => (vanishing k).map f) e
  erw [id_comp, zero_comp] at eq
  exact eq

def isImage : IsImage (factor M) where
  lift P := ⟨P.e.n, 0, by rw [comp_zero, ← P.e.c, kills, comp_zero], by simp [factor, minimal]⟩
  lift_fac P := (toDirect M _).injective (congrArg (fun f => (nearby k).map f) P.fac)

variable {k : Type} [Field k] (M : ModuleCat k)

scoped instance hasImage : HasImage (comparison M) := ⟨⟨⟨factor M, isImage M⟩⟩⟩
def imageIso : image (comparison M) ≅ minimal M :=
  IsImage.isoExt (Image.isImage _) (isImage M)

scoped instance boundaryMono : Mono (boundary M) where
  right_cancellation _ _ e := Map.ext ((isZero_zero _).eq_of_tgt _ _)
    ((cancel_mono (𝟙 M)).mp (congrArg (fun f => (vanishing k).map f) e))

/-- The lower shriek has a nonzero closed subobject killed by comparison. -/
theorem negativeShriek (h : ¬ IsZero M) :
    Mono (boundary M) ∧ (boundary M).v ≠ 0 ∧ ((boundary M) ≫ comparison M).v = 0 ∧
    ¬ Nonempty (shriek M ≅ image (comparison M)) := by
  refine ⟨inferInstance, fun e => h ((IsZero.iff_id_eq_zero _).mpr e), ?_, ?_⟩
  · change 𝟙 M ≫ 𝟙 M ≫ (0 : M ⟶ M) = 0
    simp
  · rintro ⟨e⟩
    exact h ((isZero_zero _).of_iso ((vanishing k).mapIso (e ≪≫ imageIso M)))

theorem negativeDirect (h : ¬ IsZero M) :
    ¬ Nonempty (direct M ≅ image (comparison M)) := by
  rintro ⟨e⟩
  exact h ((isZero_zero _).of_iso ((vanishing k).mapIso (e ≪≫ imageIso M)))

theorem outerDistinct (h : ¬ IsZero M) : ¬ Nonempty (shriek M ≅ direct M) := by
  rintro ⟨e⟩
  have eq : 𝟙 M ≫ e.hom.v = e.hom.n ≫ (0 : M ⟶ M) := e.hom.c
  rw [id_comp, comp_zero] at eq
  have hz := IsZero.of_epi_eq_zero ((vanishing k).map e.hom) eq
  exact h hz

end Disk
end LFInfra.StratifiedSixFunctors.PerverseIC
