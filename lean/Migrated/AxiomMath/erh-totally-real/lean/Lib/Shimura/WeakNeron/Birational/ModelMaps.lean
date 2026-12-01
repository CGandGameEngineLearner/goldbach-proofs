import Lib.Shimura.WeakNeron.Charts.Model
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.RingTheory.Henselian

/-! # Birational maps and their domains on a marked smooth model -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
namespace New.WeakNeron

variable (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K]

variable {R} {A A' : Over (Spec (.of K))}

def Model.twist (M : Model R A) (f : A ≅ A') : Model R A' := ⟨M.Y, M.e ≪≫ f, M.smooth, M.sep, M.qc⟩

def Model.prod (M : Model R A) (N : Model R A') : Model R (A ⊗ A') where
  Y := M.Y ⊗ N.Y
  e := (Functor.Monoidal.μIso (Over.pullback (specMap (algebraMap R K))) M.Y N.Y).symm ≪≫ tensorIso M.e N.e
  smooth := by have := M.smooth; have := N.smooth; show Smooth (pullback.fst _ _ ≫ M.Y.hom); infer_instance
  sep := by have := M.sep; have := N.sep; show IsSeparated (pullback.fst _ _ ≫ M.Y.hom); infer_instance
  qc := by have := M.qc; have := N.qc; show QuasiCompact (pullback.fst _ _ ≫ M.Y.hom); infer_instance

def Extends (M : Model R A) (N : Model R A') (f : A ⟶ A') (U : M.Y.left.Opens) (g : U.toScheme ⟶ N.Y.left) : Prop :=
  g ≫ N.Y.hom = U.ι ≫ M.Y.hom ∧ (M.j ∣_ U) ≫ g = (M.j ⁻¹ᵁ U).ι ≫ f.left ≫ N.j

def DefAt (M : Model R A) (N : Model R A') (f : A ⟶ A') (y : M.Y.left) : Prop :=
  ∃ (U : M.Y.left.Opens) (g : U.toScheme ⟶ N.Y.left), y ∈ U ∧ Extends M N f U g

def IsoAt (M : Model R A) (N : Model R A') (f : A ⟶ A') (y : M.Y.left) : Prop :=
  ∃ (U : M.Y.left.Opens) (g : U.toScheme ⟶ N.Y.left), y ∈ U ∧ Extends M N f U g ∧ IsOpenImmersion g

def GenIso [IsLocalRing R] (M : Model R A) (N : Model R A') (f : A ⟶ A') : Prop := ∃ y ∈ M.sp, IsoAt M N f y

def Model.Le (M N : Model R A) : Prop := ∃ g : M.Y ⟶ N.Y, IsOpenImmersion g.left ∧ M.j ≫ g.left = N.j

def Compat (M N : Model R A) : Prop :=
  ∃ (W : Model R A) (g : W.Y ⟶ M.Y) (h : W.Y ⟶ N.Y), IsOpenImmersion g.left ∧ IsOpenImmersion h.left ∧
    W.j ≫ g.left = M.j ∧ W.j ≫ h.left = N.j ∧ IsClosedImmersion (lift g h).left


section
variable [AddObj A]

/-- Translation viewed as an automorphism of the generic fibre. -/
def transl (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) : A ≅ A where
  hom := translation a
  inv := translation (-a)
  hom_inv_id := by simp [AddGrpObj.comp_neg, comp_add]
  inv_hom_id := by simp [AddGrpObj.comp_neg, comp_add]

def shear (A : Over (Spec (.of K))) [AddObj A] : Bool → (A ⊗ A ⟶ A ⊗ A)
  | true => lift (fst A A) (fst A A + snd A A)
  | false => lift (fst A A) (-(fst A A) + snd A A)

def BirLaw [IsLocalRing R] (M : Model R A) : Prop :=
  M.Irr ∧ (∀ b, GenIso (M.prod M) (M.prod M) (shear A b)) ∧ GenIso M M (-𝟙 A)

def Strict [IsLocalRing R] (M : Model R A) : Prop :=
  BirLaw M ∧ ∀ b, ∀ x ∈ M.sp,
    (∃ z, (fst M.Y M.Y).left z = x ∧ IsoAt (M.prod M) (M.prod M) (shear A b) z) ∧
    ∃ z, (snd M.Y M.Y).left z = x ∧ IsoAt (M.prod M) (M.prod M) (shear A b) z

end

def SH (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] : Prop :=
  IsDiscreteValuationRing R ∧ HenselianLocalRing R ∧ IsAlgClosed (IsLocalRing.ResidueField R) ∧ IsFractionRing R K

theorem Model.j_hom (M : Model R A) : M.j ≫ M.Y.hom = A.hom ≫ specMap (algebraMap R K) := by
  unfold Model.j; rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1; exact Over.w M.e.inv

theorem extends_id (M : Model R A) (U : M.Y.left.Opens) : Extends M M (𝟙 A) U U.ι := by
  refine ⟨rfl, ?_⟩
  rw [morphismRestrict_ι, Over.id_left, Category.id_comp]

theorem isoAt_id (M : Model R A) (y : M.Y.left) : IsoAt M M (𝟙 A) y := ⟨⊤, (⊤ : M.Y.left.Opens).ι, trivial, extends_id M ⊤, inferInstance⟩

theorem IsoAt.defAt {M : Model R A} {N : Model R A'} {f : A ⟶ A'} {y : M.Y.left} (h : IsoAt M N f y) :
    DefAt M N f y := by
  obtain ⟨U, g, hy, he, -⟩ := h; exact ⟨U, g, hy, he⟩

theorem Model.le_refl (M : Model R A) : M.Le M := ⟨𝟙 _, by rw [Over.id_left]; infer_instance, by rw [Over.id_left, Category.comp_id]⟩

theorem Model.Le.trans {M N P : Model R A} (h : M.Le N) (h' : N.Le P) : M.Le P := by
  obtain ⟨g, hg, hgj⟩ := h
  obtain ⟨g', hg', hgj'⟩ := h'
  refine ⟨g ≫ g', ?_, ?_⟩
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left, ← Category.assoc, hgj, hgj']


end New.WeakNeron
