import Lib.Shimura.AbelianScheme.Pairings

/-!
# Zariski gluing of abelian schemes and global good reduction over Dedekind bases

This file proves that abelian schemes (and `O`-actions on them) glue along arbitrary Zariski open
covers of the base scheme, and applies this to glue local good-reduction models over any Dedekind
domain `R` (in particular, the ring of integers `𝓞 K` of a number field `K`) into a single global
abelian scheme over `Spec R` — without requiring Néron-model uniqueness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Scheme Over AddMonObj AddGrpObj

namespace New

/-! ## Section 1: Gluing morphisms in `Over S` along an open cover of `S` -/

section OverCover

variable {S : Scheme.{0}} {J : Type} (U : J → S.Opens)

/-- The open cover of `S` associated to an indexed family `U : J → S.Opens` with `⨆ i, U i = ⊤`. -/
@[simps]
def opensOpenCover (hU : ⨆ i, U i = ⊤) : S.OpenCover where
  I₀ := J
  X i := U i
  f i := (U i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    have hx : x ∈ ⨆ i, U i := hU ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- Extensionality of morphisms in `Over S` along an open cover of `S`: two morphisms `f₁, f₂ : X ⟶ Y`
over `S` agree iff their pullbacks along `(U i).ι` agree for every `i`. -/
lemma hom_ext_of_opensCover (hU : ⨆ i, U i = ⊤) {X Y : Over S} (f₁ f₂ : X ⟶ Y)
    (h : ∀ i, (Over.pullback (U i).ι).map f₁ = (Over.pullback (U i).ι).map f₂) : f₁ = f₂ := by
  ext1
  refine Scheme.Cover.hom_ext ((opensOpenCover U hU).pullback₁ X.hom) _ _ fun (i : J) ↦ ?_
  have hi := congrArg CommaMorphism.left (h i)
  have h1 : pullback.fst X.hom (U i).ι ≫ f₁.left =
      ((Over.pullback (U i).ι).map f₁).left ≫ pullback.fst Y.hom (U i).ι := by
    simp [Over.pullback]
  have h2 : pullback.fst X.hom (U i).ι ≫ f₂.left =
      ((Over.pullback (U i).ι).map f₂).left ≫ pullback.fst Y.hom (U i).ι := by
    simp [Over.pullback]
  change pullback.fst X.hom (U i).ι ≫ f₁.left = pullback.fst X.hom (U i).ι ≫ f₂.left
  rw [h1, h2]
  exact congrArg (· ≫ pullback.fst Y.hom (U i).ι) hi

/-- Gluing a family of morphisms `g i : (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y`
in `Over (U i)` that agree on pairwise overlaps into a morphism `X ⟶ Y` in `Over S`. -/
def glueOverMorphisms (hU : ⨆ i, U i = ⊤) {X Y : Over S}
    (g : ∀ i, (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y)
    (hg : ∀ i j,
      pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        (g i).left ≫ pullback.fst Y.hom (U i).ι =
      pullback.snd (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        (g j).left ≫ pullback.fst Y.hom (U j).ι) : X ⟶ Y := by
  let 𝒰 : X.left.OpenCover := (opensOpenCover U hU).pullback₁ X.hom
  refine Over.homMk (𝒰.glueMorphisms (fun (i : J) ↦ (g i).left ≫ pullback.fst Y.hom (U i).ι) hg) ?_
  refine Scheme.Cover.hom_ext 𝒰 _ _ fun (i : J) ↦ ?_
  have hi := Scheme.Cover.ι_glueMorphisms 𝒰
    (fun (i : J) ↦ (g i).left ≫ pullback.fst Y.hom (U i).ι) hg i
  rw [reassoc_of% hi]
  change (g i).left ≫ pullback.fst Y.hom (U i).ι ≫ Y.hom = pullback.fst X.hom (U i).ι ≫ X.hom
  rw [pullback.condition, ← Category.assoc]
  have hw : (g i).left ≫ pullback.snd Y.hom (U i).ι = pullback.snd X.hom (U i).ι := (g i).w
  rw [hw, pullback.condition]

lemma pullback_map_glueOverMorphisms (hU : ⨆ i, U i = ⊤) {X Y : Over S}
    (g : ∀ i, (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y)
    (hg : ∀ i j,
      pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        (g i).left ≫ pullback.fst Y.hom (U i).ι =
      pullback.snd (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        (g j).left ≫ pullback.fst Y.hom (U j).ι) (i : J) :
    (Over.pullback (U i).ι).map (glueOverMorphisms U hU g hg) = g i := by
  ext1
  apply pullback.hom_ext
  · change ((Over.pullback (U i).ι).map (glueOverMorphisms U hU g hg)).left ≫
        pullback.fst Y.hom (U i).ι = (g i).left ≫ pullback.fst Y.hom (U i).ι
    simp only [Over.pullback_map_left, pullback.lift_fst, glueOverMorphisms, Over.homMk_left]
    exact Scheme.Cover.ι_glueMorphisms ((opensOpenCover U hU).pullback₁ X.hom) _ _ i
  · change ((Over.pullback (U i).ι).map (glueOverMorphisms U hU g hg)).left ≫
        pullback.snd Y.hom (U i).ι = (g i).left ≫ pullback.snd Y.hom (U i).ι
    exact ((Over.pullback (U i).ι).map (glueOverMorphisms U hU g hg)).w.trans (g i).w.symm

end OverCover

/-! ## Section 2: Restriction helpers and Zariski gluing of schemes over a base `S` -/

section OpenRestrict

variable {S : Scheme.{0}}

/-- Restrict an `Over (U : Scheme.{0})` object to a smaller open `W ≤ U`. -/
abbrev overRestrict {U W : S.Opens} (A : Over (U : Scheme.{0})) (h : W ≤ U) :
    Over (W : Scheme.{0}) :=
  (Over.pullback (S.homOfLE h)).obj A

/-- Canonical isomorphism `(A|_V)|_W ≅ A|_W` for `W ≤ V ≤ U`. -/
def overRestrictTrans {U V W : S.Opens} (A : Over (U : Scheme.{0})) (h₁ : V ≤ U) (h₂ : W ≤ V) :
    overRestrict (overRestrict A h₁) h₂ ≅ overRestrict A (h₂.trans h₁) where
  hom := Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (pullback.fst (pullback.snd A.hom (S.homOfLE h₁)) (S.homOfLE h₂) ≫
            pullback.snd A.hom (S.homOfLE h₁)) ≫ S.homOfLE h₁ = _
        rw [pullback.condition, Category.assoc, Scheme.homOfLE_homOfLE]
        rfl))
    (by simp)
  inv := Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S.homOfLE h₂)
        (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]))
      (pullback.snd _ _)
      (by simp))
    (by simp)
  hom_inv_id := by
    ext1
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · simp [pullback.condition]
    · simp
  inv_hom_id := by
    ext1
    apply pullback.hom_ext <;> simp

/-- Restrict a morphism `f : A|_{V} ⟶ B|_{V}` along `W ≤ V` to `A|_{W} ⟶ B|_{W}`. -/
def overRestrictMap {U₁ U₂ V W : S.Opens} {A : Over (U₁ : Scheme.{0})} {B : Over (U₂ : Scheme.{0})}
    {h₁ : V ≤ U₁} {h₂ : V ≤ U₂} (f : overRestrict A h₁ ⟶ overRestrict B h₂) (hWV : W ≤ V) :
    overRestrict A (hWV.trans h₁) ⟶ overRestrict B (hWV.trans h₂) :=
  (overRestrictTrans A h₁ hWV).inv ≫ (Over.pullback (S.homOfLE hWV)).map f ≫
    (overRestrictTrans B h₂ hWV).hom

@[simp]
lemma overRestrictMap_id {U V W : S.Opens} (A : Over (U : Scheme.{0})) (h : V ≤ U) (hWV : W ≤ V) :
    overRestrictMap (𝟙 (overRestrict A h)) hWV = 𝟙 (overRestrict A (hWV.trans h)) := by
  simp [overRestrictMap]

@[simp]
lemma overRestrictMap_comp {U₁ U₂ U₃ V W : S.Opens} {A : Over (U₁ : Scheme.{0})}
    {B : Over (U₂ : Scheme.{0})} {C : Over (U₃ : Scheme.{0})}
    {h₁ : V ≤ U₁} {h₂ : V ≤ U₂} {h₃ : V ≤ U₃}
    (f : overRestrict A h₁ ⟶ overRestrict B h₂) (g : overRestrict B h₂ ⟶ overRestrict C h₃)
    (hWV : W ≤ V) :
    overRestrictMap (f ≫ g) hWV = overRestrictMap f hWV ≫ overRestrictMap g hWV := by
  simp [overRestrictMap, Functor.map_comp]

/-- Restrict an isomorphism `e : A|_{V} ≅ B|_{V}` along `W ≤ V` to `A|_{W} ≅ B|_{W}`. -/
def overRestrictIso {U₁ U₂ V W : S.Opens} {A : Over (U₁ : Scheme.{0})} {B : Over (U₂ : Scheme.{0})}
    {h₁ : V ≤ U₁} {h₂ : V ≤ U₂} (e : overRestrict A h₁ ≅ overRestrict B h₂) (hWV : W ≤ V) :
    overRestrict A (hWV.trans h₁) ≅ overRestrict B (hWV.trans h₂) where
  hom := overRestrictMap e.hom hWV
  inv := overRestrictMap e.inv hWV
  hom_inv_id := by rw [← overRestrictMap_comp, e.hom_inv_id, overRestrictMap_id]
  inv_hom_id := by rw [← overRestrictMap_comp, e.inv_hom_id, overRestrictMap_id]

@[simp, reassoc]
lemma overRestrictMap_left_fst {U₁ U₂ V W : S.Opens} {A : Over (U₁ : Scheme.{0})}
    {B : Over (U₂ : Scheme.{0})} {h₁ : V ≤ U₁} {h₂ : V ≤ U₂}
    (f : overRestrict A h₁ ⟶ overRestrict B h₂) (hWV : W ≤ V) :
    (overRestrictMap f hWV).left ≫ pullback.fst B.hom (S.homOfLE (hWV.trans h₂)) =
      pullback.lift (pullback.fst A.hom (S.homOfLE (hWV.trans h₁)))
        (pullback.snd _ _ ≫ S.homOfLE hWV)
        (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) ≫
        f.left ≫ pullback.fst B.hom (S.homOfLE h₂) := by
  simp [overRestrictMap, overRestrictTrans]

/-- Canonical pullback-transitivity isomorphism `X|_{W} ≅ (X|_{V})|_{W}` for any
`X : Over S` and `W ≤ V`. -/
def overPullbackTrans {W V : S.Opens} (X : Over S) (h : W ≤ V) :
    (Over.pullback W.ι).obj X ≅ overRestrict ((Over.pullback V.ι).obj X) h where
  hom := Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S.homOfLE h)
        (by rw [Category.assoc, Scheme.homOfLE_ι, pullback.condition]))
      (pullback.snd _ _)
      (by simp))
    (by simp)
  inv := Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (pullback.fst (pullback.snd X.hom V.ι) (S.homOfLE h) ≫
            pullback.snd X.hom V.ι) ≫ V.ι = _
        rw [pullback.condition, Category.assoc, Scheme.homOfLE_ι]
        rfl))
    (by simp)
  hom_inv_id := by
    ext1
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    ext1
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · simp [pullback.condition]
    · simp

/-- Naturality of `overPullbackTrans` with respect to morphisms `f : X ⟶ Y` in `Over S`. -/
lemma overPullbackTrans_naturality {W V : S.Opens} {X Y : Over S} (f : X ⟶ Y) (h : W ≤ V) :
    (Over.pullback W.ι).map f ≫ (overPullbackTrans Y h).hom =
      (overPullbackTrans X h).hom ≫ (Over.pullback (S.homOfLE h)).map ((Over.pullback V.ι).map f) := by
  ext1
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [overPullbackTrans]
  · simp [overPullbackTrans]

end OpenRestrict

/-- Gluing data for schemes `A i : Over (U i)` over an open cover `U : J → S.Opens` of `S`. -/
structure OverGlueData (S : Scheme.{0}) {J : Type} (U : J → S.Opens) where
  hU : ⨆ i, U i = ⊤
  A : ∀ i : J, Over (U i : Scheme.{0})
  /-- Transition isomorphism on `U i ⊓ U j`: `A i |_{U i ⊓ U j} ≅ A j |_{U i ⊓ U j}`. -/
  φ : ∀ i j : J,
    overRestrict (A i) (inf_le_left : U i ⊓ U j ≤ U i) ≅
    overRestrict (A j) (inf_le_right : U i ⊓ U j ≤ U j)
  /-- Identity on the diagonal `i = j`. -/
  φ_self : ∀ i : J, (φ i i).hom.left = 𝟙 _
  /-- Cocycle on triple overlaps `U i ⊓ U j ⊓ U k`: `φ_{ij} ≫ φ_{jk} = φ_{ik}`. -/
  φ_cocycle : ∀ i j k : J,
    overRestrictMap (φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) ≫
    overRestrictMap (φ j k).hom (le_inf (inf_le_left.trans inf_le_right) inf_le_right) =
    overRestrictMap (φ i k).hom (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

namespace OverGlueData

variable {S : Scheme.{0}} {J : Type} {U : J → S.Opens} (D : OverGlueData S U)

/-- The overlap scheme `V i j = (A i)|_{U i ⊓ U j}`. -/
abbrev V (i j : J) : Scheme.{0} :=
  (overRestrict (D.A i) (inf_le_left : U i ⊓ U j ≤ U i)).left

/-- Open immersion `f i j : V i j ⟶ (A i).left`. -/
abbrev f (i j : J) : D.V i j ⟶ (D.A i).left :=
  pullback.fst (D.A i).hom (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))

instance (i j : J) : IsOpenImmersion (D.f i j) :=
  MorphismProperty.pullback_fst _ _ inferInstance

/-- Base projection `V i j ⟶ U i ⊓ U j`. -/
abbrev vHom (i j : J) : D.V i j ⟶ ((U i ⊓ U j : S.Opens) : Scheme.{0}) :=
  pullback.snd (D.A i).hom (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))

/-- Symmetry transition map `t i j : V i j ⟶ V j i`. -/
def t (i j : J) : D.V i j ⟶ D.V j i :=
  (D.φ i j).hom.left ≫
    pullback.map (D.A j).hom (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))
      (D.A j).hom (S.homOfLE (inf_le_left : U j ⊓ U i ≤ U j))
      (𝟙 _) (S.homOfLE (le_of_eq (inf_comm (U i) (U j)))) (𝟙 _) (by simp) (by simp)

@[simp, reassoc]
lemma t_fst (i j : J) : D.t i j ≫ D.f j i = (D.φ i j).hom.left ≫ pullback.fst _ _ := by
  simp [t, f]

@[simp, reassoc]
lemma t_snd (i j : J) :
    D.t i j ≫ D.vHom j i = D.vHom i j ≫ S.homOfLE (le_of_eq (inf_comm (U i) (U j))) := by
  have hw : (D.φ i j).hom.left ≫ pullback.snd _ _ = D.vHom i j := (D.φ i j).hom.w
  simp [t, vHom, reassoc_of% hw]

lemma t_id (i : J) : D.t i i = 𝟙 (D.V i i) := by
  apply pullback.hom_ext
  · rw [Category.id_comp, D.t_fst, D.φ_self, Category.id_comp]
  · rw [Category.id_comp, D.t_snd]
    simp [Scheme.homOfLE_rfl]

/-- On `U i ⊓ U j`, `t i j ≫ t j i = 𝟙`. -/
lemma t_comp_t (i j : J) : D.t i j ≫ D.t j i = 𝟙 (D.V i j) := by
  have hcoc := congrArg CommaMorphism.left (D.φ_cocycle i j i)
  have hcoc_fst := congrArg (· ≫ pullback.fst (D.A i).hom
    (S.homOfLE ((le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      U i ⊓ U j ⊓ U i ≤ U i ⊓ U i).trans inf_le_right))) hcoc
  let hle : U i ⊓ U j ≤ U i ⊓ U j ⊓ U i := le_inf le_rfl inf_le_left
  let liftV : D.V i j ⟶ (overRestrict (D.A i)
      ((inf_le_left : U i ⊓ U j ⊓ U i ≤ U i ⊓ U j).trans inf_le_left)).left :=
    pullback.lift (D.f i j) (D.vHom i j ≫ S.homOfLE hle)
      (by rw [Category.assoc, Scheme.homOfLE_homOfLE]; exact pullback.condition)
  have h1 := congrArg (liftV ≫ ·) hcoc_fst
  simp only [Category.assoc, overRestrictMap_left_fst, Over.comp_left] at h1
  apply pullback.hom_ext
  · rw [Category.id_comp, Category.assoc, D.t_fst]
    have hlhs : liftV ≫
        pullback.lift (pullback.fst (D.A i).hom _) (pullback.snd _ _ ≫ S.homOfLE inf_le_left)
          (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) ≫
        (D.φ i j).hom.left ≫
        pullback.fst (D.A j).hom (S.homOfLE inf_le_right) =
        D.t i j ≫ D.f j i := by
      rw [D.t_fst, ← Category.assoc]
      have h_id : liftV ≫
          pullback.lift (pullback.fst (D.A i).hom (S.homOfLE ((inf_le_left : U i ⊓ U j ⊓ U i ≤ U i ⊓ U j).trans inf_le_left)))
            (pullback.snd _ _ ≫ S.homOfLE inf_le_left)
            (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) = 𝟙 (D.V i j) := by
        apply pullback.hom_ext
        · simp [liftV, f]
        · simp [liftV, vHom]
      rw [h_id, Category.id_comp]
    have hrhs : liftV ≫
        pullback.lift (pullback.fst (D.A i).hom _)
          (pullback.snd _ _ ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
          (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) ≫
        (D.φ i i).hom.left ≫ pullback.fst (D.A i).hom (S.homOfLE inf_le_right) = D.f i j := by
      rw [D.φ_self]
      simp [liftV, f]
    have hmid : (liftV ≫ (overRestrictMap (D.φ i j).hom inf_le_left).left) ≫
        pullback.lift (pullback.fst (D.A j).hom _)
          (pullback.snd _ _ ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
          (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) =
        D.t i j := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [overRestrictMap_left_fst]
        simpa [Category.assoc] using hlhs
      · simp only [Category.assoc, pullback.lift_snd, D.t_snd]
        have hw : (overRestrictMap (D.φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U i ≤ U i ⊓ U j)).left ≫
            pullback.snd (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right)) =
            pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
          (overRestrictMap (D.φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U i ≤ U i ⊓ U j)).w
        rw [reassoc_of% hw]
        simp [liftV, vHom]
    rw [← Category.assoc, ← hmid]
    simpa [Category.assoc, hrhs] using h1
  · rw [Category.id_comp, Category.assoc, D.t_snd, D.t_snd_assoc]
    simp [Scheme.homOfLE_rfl]

/-- Canonical identification of `pullback (D.f i j) (D.f i k)` with `(A i)|_{U i ⊓ U j ⊓ U k}`. -/
def tripleToPullback (i j k : J) :
    (overRestrict (D.A i) (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)).left ⟶
      pullback (D.f i j) (D.f i k) :=
  pullback.lift
    (pullback.map _ _ _ _ (𝟙 _) (S.homOfLE inf_le_left) (𝟙 _) (by simp) (by simp))
    (pullback.map _ _ _ _ (𝟙 _) (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
      (𝟙 _) (by simp) (by simp))
    (by simp [f])

def pullbackToTriple (i j k : J) :
    pullback (D.f i j) (D.f i k) ⟶
      (overRestrict (D.A i) (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)).left := by
  let hrange : Set.range (pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) ⊆
      Set.range (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)) := by
    rintro _ ⟨x, rfl⟩
    have h12 : pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left =
        pullback.snd (D.f i j) (D.f i k) ≫ D.vHom i k ≫ S.homOfLE inf_le_left := by
      rw [← pullback.condition, ← Category.assoc, ← pullback.condition, ← Category.assoc,
        pullback.condition, Category.assoc, pullback.condition]
    have hmem_j : (U i).ι ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) x) ∈ U j := by
      change ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j) ≫ S.homOfLE inf_le_left ≫ (U i).ι) x ∈ U j
      rw [Scheme.homOfLE_ι]
      exact ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j) x).2.2
    have hmem_k : (U i).ι ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) x) ∈ U k := by
      rw [h12]
      change ((pullback.snd (D.f i j) (D.f i k) ≫ D.vHom i k) ≫ S.homOfLE inf_le_left ≫ (U i).ι) x ∈ U k
      rw [Scheme.homOfLE_ι]
      exact ((pullback.snd (D.f i j) (D.f i k) ≫ D.vHom i k) x).2.2
    have hmem_i : (U i).ι ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) x) ∈ U i :=
      ((pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) x).2
    refine ⟨⟨_, ⟨⟨hmem_i, hmem_j⟩, hmem_k⟩⟩, ?_⟩
    apply Subtype.ext
    change (S.homOfLE _ ≫ (U i).ι) _ = _
    rw [Scheme.homOfLE_ι]
    rfl
  refine pullback.lift (pullback.fst (D.f i j) (D.f i k) ≫ D.f i j)
    (IsOpenImmersion.lift (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i))
      (pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left) hrange) ?_
  rw [IsOpenImmersion.lift_fac]
  rw [Category.assoc, pullback.condition]

@[simp, reassoc]
lemma pullbackToTriple_snd_homOfLE (i j k : J) :
    D.pullbackToTriple i j k ≫
      pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)) ≫
      S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) =
      pullback.fst (D.f i j) (D.f i k) ≫ D.vHom i j ≫ S.homOfLE inf_le_left := by
  dsimp only [pullbackToTriple]
  rw [pullback.lift_snd_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

lemma triple_iso (i j k : J) :
    D.tripleToPullback i j k ≫ D.pullbackToTriple i j k = 𝟙 _ ∧
    D.pullbackToTriple i j k ≫ D.tripleToPullback i j k = 𝟙 _ := by
  have hfac := D.pullbackToTriple_snd_homOfLE i j k
  constructor
  · apply pullback.hom_ext
    · simp [tripleToPullback, pullbackToTriple, f]
    · rw [← cancel_mono (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)),
        Category.assoc, Category.assoc, hfac]
      simp [tripleToPullback, vHom]
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [tripleToPullback, pullbackToTriple, f]
      · rw [← cancel_mono (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))]
        simp only [Category.assoc, tripleToPullback, pullback.lift_fst_assoc, pullback.lift_snd,
          Scheme.homOfLE_homOfLE, Category.id_comp]
        exact hfac
    · apply pullback.hom_ext
      · simp [tripleToPullback, pullbackToTriple, f, pullback.condition]
      · rw [← cancel_mono (S.homOfLE (inf_le_left : U i ⊓ U k ≤ U i))]
        simp only [Category.assoc, tripleToPullback, pullback.lift_snd,
          Scheme.homOfLE_homOfLE, Category.id_comp]
        rw [hfac, ← pullback.condition, ← Category.assoc, ← pullback.condition, ← Category.assoc,
          pullback.condition, Category.assoc, pullback.condition]

/-- Transition map on triple overlaps `t' i j k : V_ij ×_{A_i} V_ik ⟶ V_jk ×_{A_j} V_ji`. -/
def t' (i j k : J) : pullback (D.f i j) (D.f i k) ⟶ pullback (D.f j k) (D.f j i) :=
  pullback.lift
    (pullback.lift (f := (D.A j).hom) (g := S.homOfLE (inf_le_left : U j ⊓ U k ≤ U j))
      (pullback.fst (D.f i j) (D.f i k) ≫ D.t i j ≫ D.f j i)
      (D.pullbackToTriple i j k ≫ pullback.snd (D.A i).hom
        (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)) ≫
        S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
      (by
        rw [Category.assoc, D.t_fst, Category.assoc, pullback.condition, ← Category.assoc]
        have hw : (D.φ i j).hom.left ≫ pullback.snd (D.A j).hom (S.homOfLE inf_le_right) =
            D.vHom i j := (D.φ i j).hom.w
        rw [Category.assoc, reassoc_of% hw, ← cancel_mono (U j).ι]
        simp only [Category.assoc, Scheme.homOfLE_ι]
        have hlift' := congrArg (· ≫ (U i).ι) (D.pullbackToTriple_snd_homOfLE i j k)
        simp only [Category.assoc, Scheme.homOfLE_ι] at hlift'
        exact hlift'.symm))
    (pullback.fst (D.f i j) (D.f i k) ≫ D.t i j)
    (by simp [f])

@[simp, reassoc]
lemma t'_snd (i j k : J) : D.t' i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.t i j :=
  pullback.lift_snd _ _ _

@[simp, reassoc]
lemma t'_fst_fst (i j k : J) :
    D.t' i j k ≫ pullback.fst _ _ ≫ D.f j k = pullback.fst _ _ ≫ D.t i j ≫ D.f j i := by
  simp [t', f]

lemma t'_pullbackToTriple (i j k : J) :
    D.tripleToPullback i j k ≫ D.t' i j k ≫ D.pullbackToTriple j k i =
      (overRestrictMap (D.φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j)).left ≫
      pullback.map (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j))
        (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_left : U j ⊓ U k ⊓ U i ≤ U j))
        (𝟙 _) (S.homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          (inf_le_left.trans inf_le_left))) (𝟙 _) (by simp) (by simp) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackToTriple, pullback.lift_fst, t'_fst_fst,
      Category.comp_id, overRestrictMap_left_fst, tripleToPullback, t_fst]
    rw [← Category.assoc]
    refine congrArg (· ≫ (D.φ i j).hom.left ≫ pullback.fst _ _) ?_
    apply pullback.hom_ext <;> simp
  · rw [← cancel_mono (S.homOfLE (inf_le_left.trans inf_le_left : U j ⊓ U k ⊓ U i ≤ U j)),
        ← cancel_mono (U j).ι]
    simp only [Category.assoc]
    rw [D.pullbackToTriple_snd_homOfLE_assoc, pullback.lift_snd_assoc, Scheme.homOfLE_ι]
    have hw : (overRestrictMap (D.φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j)).left ≫
        pullback.snd (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right)) =
        pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
      (overRestrictMap (D.φ i j).hom inf_le_left).w
    simp only [Category.assoc]
    rw [reassoc_of% hw]
    simp only [t', pullback.lift_fst_assoc, vHom, pullback.lift_snd_assoc, Scheme.homOfLE_ι]
    rw [Category.assoc, reassoc_of% (D.triple_iso i j k).1, Category.assoc, Scheme.homOfLE_ι]

lemma cocycle (i j k : J) : D.t' i j k ≫ D.t' j k i ≫ D.t' k i j = 𝟙 _ := by
  have hiso : IsIso (D.tripleToPullback i j k) :=
    ⟨D.pullbackToTriple i j k, (D.triple_iso i j k).1, (D.triple_iso i j k).2⟩
  have hmono : Mono (D.pullbackToTriple i j k) := by
    have : IsIso (D.pullbackToTriple i j k) :=
      ⟨D.tripleToPullback i j k, (D.triple_iso i j k).2, (D.triple_iso i j k).1⟩
    infer_instance
  rw [← cancel_epi (D.tripleToPullback i j k), ← cancel_mono (D.pullbackToTriple i j k)]
  simp only [Category.comp_id]
  have hstep1 := D.t'_pullbackToTriple i j k
  have hstep2 := D.t'_pullbackToTriple j k i
  have hstep3 := D.t'_pullbackToTriple k i j
  have h1 : (D.tripleToPullback i j k ≫ D.t' i j k ≫ D.t' j k i ≫ D.t' k i j) ≫
      D.pullbackToTriple i j k =
      (D.tripleToPullback i j k ≫ D.t' i j k ≫ D.pullbackToTriple j k i) ≫
      (D.tripleToPullback j k i ≫ D.t' j k i ≫ D.pullbackToTriple k i j) ≫
      (D.tripleToPullback k i j ≫ D.t' k i j ≫ D.pullbackToTriple i j k) := by
    simp only [Category.assoc, reassoc_of% (D.triple_iso j k i).2,
      reassoc_of% (D.triple_iso k i j).2]
  rw [h1, hstep1, hstep2, hstep3, (D.triple_iso i j k).1]
  apply pullback.hom_ext
  · simp only [Category.assoc, Category.id_comp, pullback.lift_fst, Category.comp_id]
    have hcomp_jk :
        pullback.map (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j))
          (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_left : U j ⊓ U k ⊓ U i ≤ U j))
          (𝟙 _) (S.homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (inf_le_left.trans inf_le_left))) (𝟙 _) (by simp) (by simp) ≫
        (overRestrictMap (D.φ j k).hom (inf_le_left : U j ⊓ U k ⊓ U i ≤ U j ⊓ U k)).left =
        (overRestrictMap (D.φ j k).hom (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).left ≫
        pullback.map (D.A k).hom (S.homOfLE (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k))
          (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_right : U j ⊓ U k ⊓ U i ≤ U k))
          (𝟙 _) (S.homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (inf_le_left.trans inf_le_left))) (𝟙 _) (by simp) (by simp) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, overRestrictMap_left_fst]
        rw [← Category.assoc]
        refine congrArg (· ≫ (D.φ j k).hom.left ≫ pullback.fst _ _) ?_
        apply pullback.hom_ext <;> simp
      · have hw1 : (overRestrictMap (D.φ j k).hom (inf_le_left : U j ⊓ U k ⊓ U i ≤ U j ⊓ U k)).left ≫
            pullback.snd _ _ = pullback.snd _ _ :=
          (overRestrictMap (D.φ j k).hom inf_le_left).w
        have hw2 : (overRestrictMap (D.φ j k).hom
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U i ⊓ U j ⊓ U k ≤ U j ⊓ U k)).left ≫
            pullback.snd (D.A k).hom (S.homOfLE inf_le_right) =
            pullback.snd (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right)) :=
          (overRestrictMap (D.φ j k).hom (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).w
        simp [Category.assoc, hw1, reassoc_of% hw2]
    rw [reassoc_of% hcomp_jk]
    rw [← Category.assoc (overRestrictMap (D.φ i j).hom _).left _ _]
    change ((overRestrictMap (D.φ i j).hom _ ≫
      overRestrictMap (D.φ j k).hom _).left) ≫ _ = _
    rw [D.φ_cocycle i j k]
    simp only [overRestrictMap_left_fst]
    have hki :
        (pullback.map (D.A k).hom (S.homOfLE (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k))
            (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_right : U j ⊓ U k ⊓ U i ≤ U k))
            (𝟙 _) (S.homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
              (inf_le_left.trans inf_le_left))) (𝟙 _) (by simp) (by simp) ≫
          pullback.map (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_right : U j ⊓ U k ⊓ U i ≤ U k))
            (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_left : U k ⊓ U i ⊓ U j ≤ U k))
            (𝟙 _) (S.homOfLE (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
              (inf_le_left.trans inf_le_left))) (𝟙 _) (by simp) (by simp)) ≫
        pullback.lift (pullback.fst (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_left : U k ⊓ U i ⊓ U j ≤ U k)))
          (pullback.snd _ _ ≫ S.homOfLE inf_le_left)
          (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) =
        pullback.map (D.A k).hom (S.homOfLE (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k))
          (D.A k).hom (S.homOfLE (inf_le_left : U k ⊓ U i ≤ U k))
          (𝟙 _) (S.homOfLE (le_inf inf_le_right (inf_le_left.trans inf_le_left))) (𝟙 _)
          (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    have hcombine :
        (overRestrictMap (D.φ i k).hom (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).left ≫
        pullback.map (D.A k).hom (S.homOfLE (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k))
          (D.A k).hom (S.homOfLE (inf_le_left : U k ⊓ U i ≤ U k))
          (𝟙 _) (S.homOfLE (le_inf inf_le_right (inf_le_left.trans inf_le_left))) (𝟙 _)
          (by simp) (by simp) =
        pullback.lift (pullback.fst (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)))
          (pullback.snd _ _ ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
          (by rw [Category.assoc, Scheme.homOfLE_homOfLE, pullback.condition]) ≫
          D.t i k := by
      apply pullback.hom_ext
      · simp [overRestrictMap_left_fst, t_fst]
      · have hw : (overRestrictMap (D.φ i k).hom
            (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U i ⊓ U j ⊓ U k ≤ U i ⊓ U k)).left ≫
            pullback.snd (D.A k).hom (S.homOfLE inf_le_right) =
            pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
          (overRestrictMap (D.φ i k).hom
            (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U i ⊓ U j ⊓ U k ≤ U i ⊓ U k)).w
        simp [reassoc_of% hw, t_snd]
    rw [Category.assoc] at hki
    rw [reassoc_of% hki, reassoc_of% hcombine]
    have htk : D.t i k ≫ (D.φ k i).hom.left ≫ pullback.fst _ _ = D.f i k := by
      rw [← D.t_fst k i, ← Category.assoc, D.t_comp_t i k, Category.id_comp]
    rw [htk]
    simp [f]
  · have hw1 : (overRestrictMap (D.φ i j).hom (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j)).left ≫
        pullback.snd (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_right)) =
        pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
      (overRestrictMap (D.φ i j).hom inf_le_left).w
    have hw2 : (overRestrictMap (D.φ j k).hom (inf_le_left : U j ⊓ U k ⊓ U i ≤ U j ⊓ U k)).left ≫
        pullback.snd (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_right)) =
        pullback.snd (D.A j).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
      (overRestrictMap (D.φ j k).hom inf_le_left).w
    have hw3 : (overRestrictMap (D.φ k i).hom (inf_le_left : U k ⊓ U i ⊓ U j ≤ U k ⊓ U i)).left ≫
        pullback.snd (D.A i).hom (S.homOfLE (inf_le_left.trans inf_le_right)) =
        pullback.snd (D.A k).hom (S.homOfLE (inf_le_left.trans inf_le_left)) :=
      (overRestrictMap (D.φ k i).hom inf_le_left).w
    simp only [Category.assoc, Category.id_comp, pullback.map, pullback.lift_snd,
      pullback.lift_snd_assoc, reassoc_of% hw3, reassoc_of% hw2,
      Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl, Category.comp_id]
    exact hw1

/-- The underlying `Scheme.GlueData` for `OverGlueData`. -/
@[simps]
def toSchemeGlueData : Scheme.GlueData.{0} where
  J := J
  U i := (D.A i).left
  V p := D.V p.1 p.2
  f i j := D.f i j
  f_id i := by
    have h : S.homOfLE (inf_le_left : U i ⊓ U i ≤ U i) = (Scheme.isoOfEq S (inf_idem (U i))).hom := by
      rw [← cancel_mono (U i).ι]; simp
    have : IsIso (S.homOfLE (inf_le_left : U i ⊓ U i ≤ U i)) := h ▸ inferInstance
    infer_instance
  f_hasPullback _ _ _ := inferInstance
  f_open _ _ := inferInstance
  t i j := D.t i j
  t_id i := D.t_id i
  t' i j k := D.t' i j k
  t_fac i j k := D.t'_snd i j k
  cocycle i j k := D.cocycle i j k

/-- The glued scheme over `S`. -/
def glued : Over S :=
  Over.mk (Multicoequalizer.desc D.toSchemeGlueData.diagram S
    (fun i : J ↦ (D.A i).hom ≫ (U i).ι)
    (by
      rintro ⟨i, j⟩
      change D.f i j ≫ (D.A i).hom ≫ (U i).ι = D.t i j ≫ D.f j i ≫ (D.A j).hom ≫ (U j).ι
      have ht := D.t_fst_assoc i j ((D.A j).hom ≫ (U j).ι)
      rw [ht, pullback.condition_assoc, pullback.condition_assoc]
      have hw : (D.φ i j).hom.left ≫ pullback.snd _ _ = D.vHom i j := (D.φ i j).hom.w
      rw [reassoc_of% hw]
      simp [vHom, Scheme.homOfLE_ι]))

/-- Canonical immersion `(Over.map (U i).ι).obj (D.A i) ⟶ D.glued` over `S`. -/
def ι (i : J) : (Over.map (U i).ι).obj (D.A i) ⟶ D.glued :=
  Over.homMk (D.toSchemeGlueData.ι i)
    (Multicoequalizer.π_desc D.toSchemeGlueData.diagram S _ _ i)

instance (i : J) : IsOpenImmersion (D.ι i).left :=
  D.toSchemeGlueData.ι_isOpenImmersion i

lemma glue_ι (i j : J) : D.t i j ≫ D.f j i ≫ (D.ι j).left = D.f i j ≫ (D.ι i).left :=
  D.toSchemeGlueData.glue_condition i j

/-- Over each `U i`, `(D.A i).left` is the pullback of `D.glued` along `(U i).ι`. -/
lemma isPullback (i : J) : IsPullback (D.A i).hom (D.ι i).left (U i).ι D.glued.hom := by
  refine IsOpenImmersion.isPullback (D.A i).hom (D.ι i).left (U i).ι D.glued.hom (D.ι i).w ?_
  ext x
  constructor
  · intro hx
    obtain ⟨j, y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    have hyS : (U j).ι ((D.A j).hom y) ∈ U i := by
      have hcomm : D.glued.hom ((D.ι j).left y) = (U j).ι ((D.A j).hom y) := by
        change ((D.ι j).left ≫ D.glued.hom) y = ((D.A j).hom ≫ (U j).ι) y
        exact congrArg (fun f : (D.A j).left ⟶ S ↦ f y) (D.ι j).w
      change D.glued.hom ((D.ι j).left y) ∈ Set.range (U i).ι at hx
      rw [hcomm, Scheme.Opens.range_ι] at hx
      exact hx
    have hmem : (U j).ι ((D.A j).hom y) ∈ U j ⊓ U i := ⟨((D.A j).hom y).2, hyS⟩
    have hy_range : (D.A j).hom y ∈ Set.range (S.homOfLE (inf_le_left : U j ⊓ U i ≤ U j)) := by
      refine ⟨⟨_, hmem⟩, ?_⟩
      apply Subtype.ext
      change (S.homOfLE (inf_le_left : U j ⊓ U i ≤ U j) ≫ (U j).ι) _ = _
      rw [Scheme.homOfLE_ι]
      rfl
    have hsurj : y ∈ Set.range (D.f j i) := by
      rw [Scheme.Pullback.range_fst]
      exact hy_range
    obtain ⟨z, rfl⟩ := hsurj
    refine ⟨D.f i j (D.t j i z), ?_⟩
    change (D.t j i ≫ D.f i j ≫ (D.ι i).left) z = (D.f j i ≫ (D.ι j).left) z
    rw [D.glue_ι j i]
  · rintro ⟨y, rfl⟩
    change D.glued.hom ((D.ι i).left y) ∈ Set.range (U i).ι
    have hcomm : D.glued.hom ((D.ι i).left y) = (U i).ι ((D.A i).hom y) := by
      change ((D.ι i).left ≫ D.glued.hom) y = ((D.A i).hom ≫ (U i).ι) y
      exact congrArg (fun f : (D.A i).left ⟶ S ↦ f y) (D.ι i).w
    rw [hcomm]
    exact ⟨(D.A i).hom y, rfl⟩

/-- Canonical restriction isomorphism `(Over.pullback (U i).ι).obj D.glued ≅ D.A i` in `Over (U i)`. -/
def pullbackIso (i : J) : (Over.pullback (U i).ι).obj D.glued ≅ D.A i where
  hom := Over.homMk ((D.isPullback i).flip.isoPullback.inv) (by simp [(D.isPullback i).flip.isoPullback_inv_snd])
  inv := Over.homMk ((D.isPullback i).flip.isoPullback.hom) (by simp [(D.isPullback i).flip.isoPullback_hom_snd])
  hom_inv_id := by ext1; simp
  inv_hom_id := by ext1; simp

@[simp, reassoc]
lemma pullbackIso_inv_fst (i : J) :
    (D.pullbackIso i).inv.left ≫ pullback.fst D.glued.hom (U i).ι = (D.ι i).left := by
  simp [pullbackIso, IsPullback.isoPullback_hom_fst]

@[simp, reassoc]
lemma pullbackIso_hom_ι (i : J) :
    (D.pullbackIso i).hom.left ≫ (D.ι i).left = pullback.fst D.glued.hom (U i).ι := by
  rw [← D.pullbackIso_inv_fst, ← Category.assoc]
  have : (D.pullbackIso i).hom.left ≫ (D.pullbackIso i).inv.left = 𝟙 _ := by
    simp
  rw [this, Category.id_comp]

/-- `D.glued` is smooth over `S` if every `D.A i` is smooth over `U i`. -/
lemma smooth_glued (h : ∀ i, Smooth (D.A i).hom) : Smooth D.glued.hom := by
  refine HasRingHomProperty.instIsZariskiLocalAtSource.of_openCover D.toSchemeGlueData.openCover
    fun i ↦ ?_
  change Smooth ((D.ι i).left ≫ D.glued.hom)
  rw [(D.ι i).w]
  change Smooth ((D.A i).hom ≫ (U i).ι)
  have : Smooth (D.A i).hom := h i
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- `D.glued` is proper over `S` if every `D.A i` is proper over `U i`. -/
lemma isProper_glued (h : ∀ i, IsProper (D.A i).hom) : IsProper D.glued.hom := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (opensOpenCover U D.hU)]
  intro i
  change IsProper (pullback.snd D.glued.hom (U i).ι)
  have heq : pullback.snd D.glued.hom (U i).ι = (D.pullbackIso i).hom.left ≫ (D.A i).hom :=
    (D.pullbackIso i).hom.w.symm
  rw [heq]
  have : IsProper (D.A i).hom := h i
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- Compatibility of `D.pullbackIso i` and `D.pullbackIso j` with the transition isomorphism `D.φ i j`
on `U i ⊓ U j`. -/
lemma pullbackIso_compat (i j : J) :
    (overPullbackTrans D.glued (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.pullbackIso i).hom ≫
      (D.φ i j).hom =
    (overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom := by
  ext1
  apply pullback.hom_ext
  · rw [← cancel_mono (D.ι j).left]
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left]
    have hL : (D.φ i j).hom.left ≫ pullback.fst (D.A j).hom (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) ≫
        (D.ι j).left = D.f i j ≫ (D.ι i).left := by
      rw [← D.t_fst_assoc, D.glue_ι i j]
    rw [hL]
    simp only [overPullbackTrans, Over.homMk_left, pullback.lift_fst_assoc,
      pullbackIso_hom_ι, Category.assoc, f, pullback.lift_fst]
  · have h1 := ((overPullbackTrans D.glued (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.pullbackIso i).hom ≫
        (D.φ i j).hom).w
    have h2 := ((overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom).w
    exact h1.trans h2.symm

/-- Gluing morphisms `g i : (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y` over `S`
from compatibility of their restrictions to `U i ⊓ U j`. -/
def glueOverOfRestrict {X Y : Over S}
    (g : ∀ i, (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y)
    (hg : ∀ i j,
      (overPullbackTrans X (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (g i) ≫
        (overPullbackTrans Y (inf_le_left : U i ⊓ U j ≤ U i)).inv =
      (overPullbackTrans X (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (g j) ≫
        (overPullbackTrans Y (inf_le_right : U i ⊓ U j ≤ U j)).inv) : X ⟶ Y :=
  glueOverMorphisms U D.hU g fun i j ↦ by
    let hrange : Set.range (pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        pullback.snd X.hom (U i).ι ≫ (U i).ι) ⊆ Set.range (U i ⊓ U j).ι := by
      rintro _ ⟨x, rfl⟩
      have h12 : pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U i).ι ≫ (U i).ι =
          pullback.snd (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U j).ι ≫ (U j).ι := by
        rw [← pullback.condition, ← Category.assoc, ← pullback.condition, ← Category.assoc,
          pullback.condition, Category.assoc, pullback.condition]
      have hi_mem : (pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U i).ι ≫ (U i).ι) x ∈ U i :=
        ((pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U i).ι) x).2
      have hj_mem : (pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U i).ι ≫ (U i).ι) x ∈ U j := by
        rw [h12]
        exact ((pullback.snd (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.snd X.hom (U j).ι) x).2
      exact ⟨⟨_, ⟨hi_mem, hj_mem⟩⟩, rfl⟩
    let lU := IsOpenImmersion.lift (U i ⊓ U j).ι
      (pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        pullback.snd X.hom (U i).ι ≫ (U i).ι) hrange
    have hlU : lU ≫ (U i ⊓ U j).ι =
        pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
        pullback.snd X.hom (U i).ι ≫ (U i).ι := IsOpenImmersion.lift_fac _ _ _
    let p : pullback (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ⟶
        ((Over.pullback (U i ⊓ U j).ι).obj X).left :=
      pullback.lift
        (pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) ≫
          pullback.fst X.hom (U i).ι) lU (by rw [hlU, Category.assoc, pullback.condition])
    have hp_i : p ≫ (overPullbackTrans X (inf_le_left : U i ⊓ U j ≤ U i)).hom.left ≫
        pullback.fst _ _ = pullback.fst (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) := by
      apply pullback.hom_ext
      · simp [p, overPullbackTrans]
      · rw [← cancel_mono (U i).ι]
        simp only [Category.assoc, overPullbackTrans, Over.homMk_left, pullback.lift_fst_assoc,
          pullback.lift_snd, Scheme.homOfLE_ι, p, pullback.lift_snd_assoc]
        exact hlU
    have hp_j : p ≫ (overPullbackTrans X (inf_le_right : U i ⊓ U j ≤ U j)).hom.left ≫
        pullback.fst _ _ = pullback.snd (pullback.fst X.hom (U i).ι) (pullback.fst X.hom (U j).ι) := by
      apply pullback.hom_ext
      · simp [p, overPullbackTrans, pullback.condition]
      · rw [← cancel_mono (U j).ι]
        simp only [Category.assoc, overPullbackTrans, Over.homMk_left, pullback.lift_fst_assoc,
          pullback.lift_snd, Scheme.homOfLE_ι, p, pullback.lift_snd_assoc]
        rw [hlU, ← pullback.condition, ← Category.assoc, ← pullback.condition,
          ← Category.assoc, pullback.condition, Category.assoc, pullback.condition]
    have hcomp := congrArg (fun m ↦ p ≫ m.left ≫ pullback.fst Y.hom (U i ⊓ U j).ι) (hg i j)
    have h_side (k : J) (hk : U i ⊓ U j ≤ U k) :
        ((overPullbackTrans X hk).hom ≫ (Over.pullback (S.homOfLE hk)).map (g k) ≫
          (overPullbackTrans Y hk).inv).left ≫ pullback.fst Y.hom (U i ⊓ U j).ι =
        (overPullbackTrans X hk).hom.left ≫ pullback.fst _ _ ≫ (g k).left ≫
          pullback.fst Y.hom (U k).ι := by
      simp [overPullbackTrans]
    rw [h_side i inf_le_left, h_side j inf_le_right, reassoc_of% hp_i, reassoc_of% hp_j] at hcomp
    exact hcomp

lemma pullback_map_glueOverOfRestrict {X Y : Over S}
    (g : ∀ i, (Over.pullback (U i).ι).obj X ⟶ (Over.pullback (U i).ι).obj Y)
    (hg : ∀ i j,
      (overPullbackTrans X (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (g i) ≫
        (overPullbackTrans Y (inf_le_left : U i ⊓ U j ≤ U i)).inv =
      (overPullbackTrans X (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
        (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (g j) ≫
        (overPullbackTrans Y (inf_le_right : U i ⊓ U j ≤ U j)).inv) (i : J) :
    (Over.pullback (U i).ι).map (D.glueOverOfRestrict g hg) = g i :=
  pullback_map_glueOverMorphisms U D.hU g _ i

end OverGlueData

/-! ## Section 3: Zariski gluing of abelian schemes and `O`-actions over an arbitrary base `S` -/

/-- Gluing data for abelian schemes `A i : Over (U i)` over an open cover `U : J → S.Opens` of `S`,
with additive transition isomorphisms on overlaps `U i ⊓ U j`. -/
structure AbelianGlueData (S : Scheme.{0}) {J : Type} (U : J → S.Opens) extends
    OverGlueData S U where
  [abelian : ∀ i : J, IsAbelianScheme (A i)]
  φ_add : ∀ i j : J, IsAddMonHom (φ i j).hom

attribute [instance] AbelianGlueData.abelian AbelianGlueData.φ_add

namespace AbelianGlueData

variable {S : Scheme.{0}} {J : Type} {U : J → S.Opens} (D : AbelianGlueData S U)

/-- Helper: `overPullbackTrans` commutes with the monoidal unit `εIso` of `Over.pullback`. -/
@[reassoc]
private lemma overPullbackTrans_εIso {W V : S.Opens} (h : W ≤ V) :
    (Functor.Monoidal.εIso (Over.pullback W.ι)).hom ≫ (overPullbackTrans (𝟙_ (Over S)) h).hom =
      (Functor.Monoidal.εIso (Over.pullback (S.homOfLE h))).hom ≫
        (Over.pullback (S.homOfLE h)).map (Functor.Monoidal.εIso (Over.pullback V.ι)).hom := by
  ext1
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [overPullbackTrans, Functor.Monoidal.εIso, Over.ε_pullback_left]
    · simp [overPullbackTrans, Functor.Monoidal.εIso, Over.ε_pullback_left]
  · simp [overPullbackTrans, Functor.Monoidal.εIso, Over.ε_pullback_left]

/-- Helper: `overPullbackTrans` commutes with the monoidal tensor `μIso` of `Over.pullback`. -/
@[reassoc]
private lemma overPullbackTrans_μIso {W V : S.Opens} (X Y : Over S) (h : W ≤ V) :
    ((overPullbackTrans X h).hom ⊗ₘ (overPullbackTrans Y h).hom) ≫
      (Functor.Monoidal.μIso (Over.pullback (S.homOfLE h)) _ _).hom ≫
      (Over.pullback (S.homOfLE h)).map (Functor.Monoidal.μIso (Over.pullback V.ι) X Y).hom =
    (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).hom ≫
      (overPullbackTrans (X ⊗ Y) h).hom := by
  have h1 : (Functor.Monoidal.μIso (Over.pullback (S.homOfLE h)) _ _).hom ≫
      (Over.pullback (S.homOfLE h)).map (Functor.Monoidal.μIso (Over.pullback V.ι) X Y).hom ≫
      (Over.pullback (S.homOfLE h)).map ((Over.pullback V.ι).map (fst X Y)) =
      fst _ _ := by
    rw [← Functor.map_comp]
    have hf : (Functor.Monoidal.μIso (Over.pullback V.ι) X Y).hom ≫ (Over.pullback V.ι).map (fst X Y) =
        fst _ _ := by
      simp [Functor.Monoidal.μIso]
    rw [hf]
    simp [Functor.Monoidal.μIso]
  have h2 : (Functor.Monoidal.μIso (Over.pullback (S.homOfLE h)) _ _).hom ≫
      (Over.pullback (S.homOfLE h)).map (Functor.Monoidal.μIso (Over.pullback V.ι) X Y).hom ≫
      (Over.pullback (S.homOfLE h)).map ((Over.pullback V.ι).map (snd X Y)) =
      snd _ _ := by
    rw [← Functor.map_comp]
    have hs : (Functor.Monoidal.μIso (Over.pullback V.ι) X Y).hom ≫ (Over.pullback V.ι).map (snd X Y) =
        snd _ _ := by
      simp [Functor.Monoidal.μIso]
    rw [hs]
    simp [Functor.Monoidal.μIso]
  rw [← cancel_mono ((overPullbackTrans (X ⊗ Y) h).inv ≫ (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).inv)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : (overPullbackTrans (X ⊗ Y) h).inv ≫ (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).inv ≫
        fst _ _ =
        (Over.pullback (S.homOfLE h)).map ((Over.pullback V.ι).map (fst X Y)) ≫
          (overPullbackTrans X h).inv := by
      have hm : (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).inv ≫ fst _ _ =
          (Over.pullback W.ι).map (fst X Y) := by
        rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
      rw [hm, Iso.inv_comp_eq, ← Category.assoc, ← overPullbackTrans_naturality (fst X Y) h]
      simp
    simp only [Category.assoc, hfst]
    rw [reassoc_of% h1]
    simp
  · have hsnd : (overPullbackTrans (X ⊗ Y) h).inv ≫ (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).inv ≫
        snd _ _ =
        (Over.pullback (S.homOfLE h)).map ((Over.pullback V.ι).map (snd X Y)) ≫
          (overPullbackTrans Y h).inv := by
      have hm : (Functor.Monoidal.μIso (Over.pullback W.ι) X Y).inv ≫ snd _ _ =
          (Over.pullback W.ι).map (snd X Y) := by
        rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
      rw [hm, Iso.inv_comp_eq, ← Category.assoc, ← overPullbackTrans_naturality (snd X Y) h]
      simp
    simp only [Category.assoc, hsnd]
    rw [reassoc_of% h2]
    simp

/-- Transported zero morphism on `U i`. -/
def localZero (i : J) :
    (Over.pullback (U i).ι).obj (𝟙_ (Over S)) ⟶ (Over.pullback (U i).ι).obj D.glued :=
  (Functor.Monoidal.εIso (Over.pullback (U i).ι)).inv ≫
    AddMonObj.zero ≫ (D.pullbackIso i).inv

/-- Glued zero section `0 : 𝟙_ (Over S) ⟶ D.glued`. -/
def gluedZero : 𝟙_ (Over S) ⟶ D.glued :=
  D.glueOverOfRestrict D.localZero fun i j ↦ by
    rw [← cancel_epi (Functor.Monoidal.εIso (Over.pullback (U i ⊓ U j).ι)).hom,
        ← cancel_mono ((overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
          (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← D.pullbackIso_compat i j]
    simp only [Iso.inv_hom_id_assoc]
    rw [overPullbackTrans_εIso_assoc (inf_le_left : U i ⊓ U j ≤ U i),
        overPullbackTrans_εIso_assoc (inf_le_right : U i ⊓ U j ≤ U j)]
    have hloc0 (k : J) : (Functor.Monoidal.εIso (Over.pullback (U k).ι)).hom ≫ D.localZero k ≫
        (D.pullbackIso k).hom = AddMonObj.zero := by
      simp [localZero]
    rw [← Category.assoc ((Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.localZero i)),
        ← Functor.map_comp, ← Category.assoc ((Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map _),
        ← Functor.map_comp, hloc0 i]
    rw [← Functor.map_comp, ← Functor.map_comp, hloc0 j]
    have h0_i : (Functor.Monoidal.εIso (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)))).hom ≫
        (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (AddMonObj.zero (X := D.A i)) =
        AddMonObj.zero := by
      unfold pullbackAddObj; rfl
    have h0_j : (Functor.Monoidal.εIso (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)))).hom ≫
        (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (AddMonObj.zero (X := D.A j)) =
        AddMonObj.zero := by
      unfold pullbackAddObj; rfl
    rw [reassoc_of% h0_i, h0_j]
    exact IsAddMonHom.zero_hom (D.φ i j).hom

/-- Transported addition morphism on `U i`. -/
def localAdd (i : J) :
    (Over.pullback (U i).ι).obj (D.glued ⊗ D.glued) ⟶ (Over.pullback (U i).ι).obj D.glued :=
  (Functor.Monoidal.μIso (Over.pullback (U i).ι) D.glued D.glued).inv ≫
    ((D.pullbackIso i).hom ⊗ₘ (D.pullbackIso i).hom) ≫
    AddMonObj.add ≫ (D.pullbackIso i).inv

/-- Glued addition morphism `D.glued ⊗ D.glued ⟶ D.glued`. -/
def gluedAdd : D.glued ⊗ D.glued ⟶ D.glued :=
  D.glueOverOfRestrict D.localAdd fun i j ↦ by
    let e_i := (overPullbackTrans D.glued (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.pullbackIso i).hom
    let e_j := (overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom
    rw [← cancel_epi (Functor.Monoidal.μIso (Over.pullback (U i ⊓ U j).ι) D.glued D.glued).hom,
        ← cancel_mono e_j]
    have heq : e_i ≫ (D.φ i j).hom = e_j := D.pullbackIso_compat i j
    have hadd_i : Functor.LaxMonoidal.μ (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)))
          (D.A i) (D.A i) ≫
        (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map AddMonObj.add =
        AddMonObj.add := by
      unfold pullbackAddObj; rfl
    have hadd_j : Functor.LaxMonoidal.μ (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)))
          (D.A j) (D.A j) ≫
        (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map AddMonObj.add =
        AddMonObj.add := by
      unfold pullbackAddObj; rfl
    calc (Functor.Monoidal.μIso (Over.pullback (U i ⊓ U j).ι) D.glued D.glued).hom ≫
          ((overPullbackTrans (D.glued ⊗ D.glued) inf_le_left).hom ≫
            (Over.pullback (S.homOfLE inf_le_left)).map (D.localAdd i) ≫
            (overPullbackTrans D.glued inf_le_left).inv) ≫ e_j
        = ((overPullbackTrans D.glued inf_le_left).hom ⊗ₘ (overPullbackTrans D.glued inf_le_left).hom) ≫
          (Functor.Monoidal.μIso (Over.pullback (S.homOfLE inf_le_left)) _ _).hom ≫
          (Over.pullback (S.homOfLE inf_le_left)).map
            ((Functor.Monoidal.μIso (Over.pullback (U i).ι) D.glued D.glued).hom ≫ D.localAdd i) ≫
          (Over.pullback (S.homOfLE inf_le_left)).map (D.pullbackIso i).hom ≫ (D.φ i j).hom := by
            rw [← heq]
            simp only [Category.assoc, e_i, Iso.inv_hom_id_assoc]
            rw [← overPullbackTrans_μIso_assoc D.glued D.glued inf_le_left]
            simp only [Category.assoc, Functor.map_comp]
      _ = (e_i ⊗ₘ e_i) ≫ AddMonObj.add ≫ (D.φ i j).hom := by
            have hloc : (Functor.Monoidal.μIso (Over.pullback (U i).ι) D.glued D.glued).hom ≫ D.localAdd i ≫
                (D.pullbackIso i).hom = ((D.pullbackIso i).hom ⊗ₘ (D.pullbackIso i).hom) ≫ AddMonObj.add := by
              simp [localAdd]
            rw [← Category.assoc _ ((Over.pullback (S.homOfLE inf_le_left)).map (D.pullbackIso i).hom),
                ← Functor.map_comp, Category.assoc, hloc, Functor.map_comp]
            have hμ := Functor.LaxMonoidal.μ_natural (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)))
              (D.pullbackIso i).hom (D.pullbackIso i).hom
            change ((overPullbackTrans D.glued inf_le_left).hom ⊗ₘ (overPullbackTrans D.glued inf_le_left).hom) ≫
              (Functor.LaxMonoidal.μ (Over.pullback (S.homOfLE inf_le_left)) _ _ ≫
                (Over.pullback (S.homOfLE inf_le_left)).map ((D.pullbackIso i).hom ⊗ₘ (D.pullbackIso i).hom) ≫
                (Over.pullback (S.homOfLE inf_le_left)).map AddMonObj.add) ≫ (D.φ i j).hom = _
            rw [← Category.assoc (Functor.LaxMonoidal.μ _ _ _), ← hμ, Category.assoc, Category.assoc,
                reassoc_of% hadd_i, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      _ = (e_i ⊗ₘ e_i) ≫ ((D.φ i j).hom ⊗ₘ (D.φ i j).hom) ≫ AddMonObj.add := by
            rw [← IsAddMonHom.add_hom (D.φ i j).hom]
      _ = (e_j ⊗ₘ e_j) ≫ AddMonObj.add := by
            rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
            exact congrArg (fun m ↦ (m ⊗ₘ m) ≫ AddMonObj.add) heq
      _ = (Functor.Monoidal.μIso (Over.pullback (U i ⊓ U j).ι) D.glued D.glued).hom ≫
          ((overPullbackTrans (D.glued ⊗ D.glued) inf_le_right).hom ≫
            (Over.pullback (S.homOfLE inf_le_right)).map (D.localAdd j) ≫
            (overPullbackTrans D.glued inf_le_right).inv) ≫ e_j := by
            symm
            simp only [Category.assoc, e_j, Iso.inv_hom_id_assoc]
            rw [← overPullbackTrans_μIso_assoc D.glued D.glued inf_le_right]
            have hloc : (Functor.Monoidal.μIso (Over.pullback (U j).ι) D.glued D.glued).hom ≫ D.localAdd j ≫
                (D.pullbackIso j).hom = ((D.pullbackIso j).hom ⊗ₘ (D.pullbackIso j).hom) ≫ AddMonObj.add := by
              simp [localAdd]
            rw [← Functor.map_comp, ← Functor.map_comp, hloc, Functor.map_comp]
            have hμ := Functor.LaxMonoidal.μ_natural (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)))
              (D.pullbackIso j).hom (D.pullbackIso j).hom
            change ((overPullbackTrans D.glued inf_le_right).hom ⊗ₘ (overPullbackTrans D.glued inf_le_right).hom) ≫
              (Functor.LaxMonoidal.μ (Over.pullback (S.homOfLE inf_le_right)) _ _ ≫
                (Over.pullback (S.homOfLE inf_le_right)).map ((D.pullbackIso j).hom ⊗ₘ (D.pullbackIso j).hom) ≫
                (Over.pullback (S.homOfLE inf_le_right)).map AddMonObj.add) = _
            rw [← Category.assoc (Functor.LaxMonoidal.μ _ _ _), ← hμ, Category.assoc,
                hadd_j, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- Transported negation morphism on `U i`. -/
def localNeg (i : J) :
    (Over.pullback (U i).ι).obj D.glued ⟶ (Over.pullback (U i).ι).obj D.glued :=
  (D.pullbackIso i).hom ≫ AddGrpObj.neg ≫ (D.pullbackIso i).inv

/-- Glued negation morphism `D.glued ⟶ D.glued`. -/
def gluedNeg : D.glued ⟶ D.glued :=
  D.glueOverOfRestrict D.localNeg fun i j ↦ by
    let e_i := (overPullbackTrans D.glued (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.pullbackIso i).hom
    let e_j := (overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom
    have heq : e_i ≫ (D.φ i j).hom = e_j := D.pullbackIso_compat i j
    have hneg_i : (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (AddGrpObj.neg (X := D.A i)) =
        AddGrpObj.neg := by
      unfold pullbackAddObj; rfl
    have hneg_j : (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (AddGrpObj.neg (X := D.A j)) =
        AddGrpObj.neg := by
      unfold pullbackAddObj; rfl
    have hneg_φ : AddGrpObj.neg ≫ (D.φ i j).hom = (D.φ i j).hom ≫ AddGrpObj.neg := by
      change (-𝟙 _) ≫ (D.φ i j).hom = (D.φ i j).hom ≫ (-𝟙 _)
      rw [neg_comp, comp_neg, Category.id_comp, Category.comp_id]
    rw [← cancel_mono e_j]
    calc ((overPullbackTrans D.glued inf_le_left).hom ≫
            (Over.pullback (S.homOfLE inf_le_left)).map (D.localNeg i) ≫
            (overPullbackTrans D.glued inf_le_left).inv) ≫ e_j
        = e_i ≫ (Over.pullback (S.homOfLE inf_le_left)).map (AddGrpObj.neg (X := D.A i)) ≫ (D.φ i j).hom := by
            rw [← heq]
            simp only [Category.assoc, e_i, Iso.inv_hom_id_assoc]
            rw [← Category.assoc ((Over.pullback (S.homOfLE inf_le_left)).map (D.localNeg i)),
                ← Functor.map_comp]
            have hloc : D.localNeg i ≫ (D.pullbackIso i).hom = (D.pullbackIso i).hom ≫ AddGrpObj.neg := by
              simp [localNeg]
            rw [hloc, Functor.map_comp, Category.assoc]
      _ = e_i ≫ AddGrpObj.neg ≫ (D.φ i j).hom := by rw [hneg_i]
      _ = e_i ≫ (D.φ i j).hom ≫ AddGrpObj.neg := by rw [hneg_φ]
      _ = e_j ≫ AddGrpObj.neg := by rw [← Category.assoc, heq]
      _ = ((overPullbackTrans D.glued inf_le_right).hom ≫
            (Over.pullback (S.homOfLE inf_le_right)).map (D.localNeg j) ≫
            (overPullbackTrans D.glued inf_le_right).inv) ≫ e_j := by
            simp only [Category.assoc, e_j, Iso.inv_hom_id_assoc]
            rw [← Functor.map_comp]
            have hloc : D.localNeg j ≫ (D.pullbackIso j).hom = (D.pullbackIso j).hom ≫ AddGrpObj.neg := by
              simp [localNeg]
            rw [hloc, Functor.map_comp, hneg_j]

/-- `AddMonObj` instance on `D.glued`, checked locally on each `U i`. -/
instance instAddMonObj : AddMonObj D.glued where
  zero := D.gluedZero
  add := D.gluedAdd
  zero_add := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    change F.map (D.gluedZero ▷ D.glued ≫ D.gluedAdd) = F.map (λ_ D.glued).hom
    rw [Functor.map_comp, ← cancel_epi (Functor.Monoidal.μIso F (𝟙_ _) D.glued).hom,
        ← cancel_mono e.hom]
    have h0 : F.map D.gluedZero = D.localZero i := D.pullback_map_glueOverOfRestrict D.localZero _ i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hnat := Functor.LaxMonoidal.μ_natural F D.gluedZero (𝟙 D.glued)
    change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (D.gluedZero ▷ D.glued)) ≫
      F.map D.gluedAdd ≫ e.hom = _
    rw [show D.gluedZero ▷ D.glued = D.gluedZero ⊗ₘ 𝟙 D.glued from rfl, ← hnat,
        Category.assoc, ha, h0, CategoryTheory.Functor.map_id]
    have hlocA : Functor.LaxMonoidal.μ F D.glued D.glued ≫ D.localAdd i ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := by
      change (Functor.Monoidal.μIso F D.glued D.glued).hom ≫ D.localAdd i ≫ e.hom = _
      simp [localAdd, F, e]
    rw [hlocA]
    have hlu := Functor.LaxMonoidal.left_unitality F D.glued
    rw [← cancel_epi ((Functor.Monoidal.εIso F).hom ▷ F.obj D.glued)]
    calc ((Functor.Monoidal.εIso F).hom ▷ F.obj D.glued) ≫
          ((D.localZero i ⊗ₘ 𝟙 (F.obj D.glued)) ≫ (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add)
        = (AddMonObj.zero ⊗ₘ e.hom) ≫ AddMonObj.add := by
            rw [← Category.assoc, ← Category.assoc, ← tensorHom_id,
              MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom]
            simp [localZero, F, e]
      _ = (𝟙 _ ⊗ₘ e.hom) ≫ (AddMonObj.zero ▷ D.A i) ≫ AddMonObj.add := by
            rw [← Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
              Category.id_comp, Category.comp_id]
      _ = (𝟙 _ ⊗ₘ e.hom) ≫ (λ_ (D.A i)).hom := by rw [AddMonObj.zero_add]
      _ = (λ_ (F.obj D.glued)).hom ≫ e.hom := by
            rw [id_tensorHom]; exact leftUnitor_naturality e.hom
      _ = ((Functor.Monoidal.εIso F).hom ▷ F.obj D.glued) ≫
          Functor.LaxMonoidal.μ F (𝟙_ (Over S)) D.glued ≫ F.map (λ_ D.glued).hom ≫ e.hom := by
            rw [hlu]; simp [Functor.Monoidal.εIso, Category.assoc]
  add_zero := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    change F.map (D.glued ◁ D.gluedZero ≫ D.gluedAdd) = F.map (ρ_ D.glued).hom
    rw [Functor.map_comp, ← cancel_epi (Functor.Monoidal.μIso F D.glued (𝟙_ _)).hom,
        ← cancel_mono e.hom]
    have h0 : F.map D.gluedZero = D.localZero i := D.pullback_map_glueOverOfRestrict D.localZero _ i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hnat := Functor.LaxMonoidal.μ_natural F (𝟙 D.glued) D.gluedZero
    change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (D.glued ◁ D.gluedZero)) ≫
      F.map D.gluedAdd ≫ e.hom = _
    rw [show D.glued ◁ D.gluedZero = 𝟙 D.glued ⊗ₘ D.gluedZero from rfl, ← hnat,
        Category.assoc, ha, h0, CategoryTheory.Functor.map_id]
    have hlocA : Functor.LaxMonoidal.μ F D.glued D.glued ≫ D.localAdd i ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := by
      change (Functor.Monoidal.μIso F D.glued D.glued).hom ≫ D.localAdd i ≫ e.hom = _
      simp [localAdd, F, e]
    rw [hlocA]
    have hru := Functor.LaxMonoidal.right_unitality F D.glued
    rw [← cancel_epi (F.obj D.glued ◁ (Functor.Monoidal.εIso F).hom)]
    calc (F.obj D.glued ◁ (Functor.Monoidal.εIso F).hom) ≫
          ((𝟙 (F.obj D.glued) ⊗ₘ D.localZero i) ≫ (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add)
        = (e.hom ⊗ₘ AddMonObj.zero) ≫ AddMonObj.add := by
            rw [← Category.assoc, ← Category.assoc, ← id_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom]
            simp [localZero, F, e]
      _ = (e.hom ⊗ₘ 𝟙 _) ≫ (D.A i ◁ AddMonObj.zero) ≫ AddMonObj.add := by
            rw [← Category.assoc, ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
              Category.id_comp, Category.comp_id]
      _ = (e.hom ⊗ₘ 𝟙 _) ≫ (ρ_ (D.A i)).hom := by rw [AddMonObj.add_zero]
      _ = (ρ_ (F.obj D.glued)).hom ≫ e.hom := by
            rw [tensorHom_id]; exact rightUnitor_naturality e.hom
      _ = (F.obj D.glued ◁ (Functor.Monoidal.εIso F).hom) ≫
          Functor.LaxMonoidal.μ F D.glued (𝟙_ (Over S)) ≫ F.map (ρ_ D.glued).hom ≫ e.hom := by
            rw [hru]; simp [Functor.Monoidal.εIso, Category.assoc]
  add_assoc := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hlocA : Functor.LaxMonoidal.μ F D.glued D.glued ≫ D.localAdd i ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := by
      change (Functor.Monoidal.μIso F D.glued D.glued).hom ≫ D.localAdd i ≫ e.hom = _
      simp [localAdd, F, e]
    change F.map ((D.gluedAdd ▷ D.glued) ≫ D.gluedAdd) =
      F.map ((α_ D.glued D.glued D.glued).hom ≫ (D.glued ◁ D.gluedAdd) ≫ D.gluedAdd)
    rw [← cancel_epi (Functor.Monoidal.μIso F (D.glued ⊗ D.glued) D.glued).hom,
        ← cancel_epi ((Functor.Monoidal.μIso F D.glued D.glued).hom ▷ F.obj D.glued),
        ← cancel_mono e.hom]
    have hnatL := Functor.LaxMonoidal.μ_natural F D.gluedAdd (𝟙 D.glued)
    have hnatR := Functor.LaxMonoidal.μ_natural F (𝟙 D.glued) D.gluedAdd
    have hassocF := Functor.LaxMonoidal.associativity F D.glued D.glued D.glued
    have hLHS : ((Functor.Monoidal.μIso F D.glued D.glued).hom ▷ F.obj D.glued) ≫
        (Functor.Monoidal.μIso F (D.glued ⊗ D.glued) D.glued).hom ≫
        F.map ((D.gluedAdd ▷ D.glued) ≫ D.gluedAdd) ≫ e.hom =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (AddMonObj.add ▷ D.A i) ≫ AddMonObj.add := by
      rw [Functor.map_comp, show D.gluedAdd ▷ D.glued = D.gluedAdd ⊗ₘ 𝟙 D.glued from rfl]
      change ((Functor.Monoidal.μIso F D.glued D.glued).hom ▷ F.obj D.glued) ≫
        (Functor.LaxMonoidal.μ F _ _ ≫ F.map (D.gluedAdd ⊗ₘ 𝟙 D.glued)) ≫
        F.map D.gluedAdd ≫ e.hom = _
      rw [← hnatL, Category.assoc, ha, CategoryTheory.Functor.map_id, hlocA]
      rw [← Category.assoc, ← Category.assoc, ← tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [Category.assoc, Category.id_comp, Category.comp_id]
      have hlocA' : (Functor.Monoidal.μIso F D.glued D.glued).hom ≫ D.localAdd i ≫ e.hom =
          (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := hlocA
      rw [hlocA', ← tensorHom_id, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    have hRHS : ((Functor.Monoidal.μIso F D.glued D.glued).hom ▷ F.obj D.glued) ≫
        (Functor.Monoidal.μIso F (D.glued ⊗ D.glued) D.glued).hom ≫
        F.map ((α_ D.glued D.glued D.glued).hom ≫ (D.glued ◁ D.gluedAdd) ≫ D.gluedAdd) ≫ e.hom =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (α_ (D.A i) (D.A i) (D.A i)).hom ≫
          (D.A i ◁ AddMonObj.add) ≫ AddMonObj.add := by
      rw [Functor.map_comp, Functor.map_comp, show D.glued ◁ D.gluedAdd = 𝟙 D.glued ⊗ₘ D.gluedAdd from rfl]
      change ((Functor.LaxMonoidal.μ F D.glued D.glued ▷ F.obj D.glued) ≫
        Functor.LaxMonoidal.μ F (D.glued ⊗ D.glued) D.glued ≫
        F.map (α_ D.glued D.glued D.glued).hom) ≫
        F.map (𝟙 D.glued ⊗ₘ D.gluedAdd) ≫ F.map D.gluedAdd ≫ e.hom = _
      rw [hassocF]
      simp only [Category.assoc]
      rw [← Category.assoc (Functor.LaxMonoidal.μ F D.glued (D.glued ⊗ D.glued)), ← hnatR,
          Category.assoc, ha, CategoryTheory.Functor.map_id, hlocA]
      rw [← id_tensorHom, ← Category.assoc (𝟙 (F.obj D.glued) ⊗ₘ _),
        ← Category.assoc ((𝟙 (F.obj D.glued) ⊗ₘ _) ≫ _),
        MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [Category.assoc, Category.id_comp, Category.comp_id]
      rw [hlocA]
      have hsplit : (e.hom ⊗ₘ ((e.hom ⊗ₘ e.hom) ≫ AddMonObj.add)) =
          (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ (𝟙 (D.A i) ⊗ₘ AddMonObj.add) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      have hnatα : (α_ (F.obj D.glued) (F.obj D.glued) (F.obj D.glued)).hom ≫
          (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) = ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫
          (α_ (D.A i) (D.A i) (D.A i)).hom := (associator_naturality e.hom e.hom e.hom).symm
      rw [hsplit, Category.assoc, reassoc_of% hnatα]
      simp [Category.assoc, id_tensorHom]
    simp only [Category.assoc] at hLHS hRHS ⊢
    rw [hLHS, hRHS, AddMonObj.add_assoc]

/-- `IsCommAddMonObj` instance on `D.glued`. -/
instance instIsCommAddMonObj : IsCommAddMonObj D.glued where
  add_comm := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hlocA : Functor.LaxMonoidal.μ F D.glued D.glued ≫ D.localAdd i ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := by
      change (Functor.Monoidal.μIso F D.glued D.glued).hom ≫ D.localAdd i ≫ e.hom = _
      simp [localAdd, F, e]
    change F.map ((β_ D.glued D.glued).hom ≫ D.gluedAdd) = F.map D.gluedAdd
    rw [← cancel_epi (Functor.Monoidal.μIso F D.glued D.glued).hom, ← cancel_mono e.hom]
    have hbr := Functor.Braided.braided (F := F) D.glued D.glued
    rw [Functor.map_comp]
    change (Functor.LaxMonoidal.μ F D.glued D.glued ≫ F.map (β_ D.glued D.glued).hom) ≫
      F.map D.gluedAdd ≫ e.hom =
      Functor.LaxMonoidal.μ F D.glued D.glued ≫ F.map D.gluedAdd ≫ e.hom
    rw [hbr, ha, Category.assoc, hlocA, ← Category.assoc (β_ _ _).hom,
        ← BraidedCategory.braiding_naturality, Category.assoc, IsCommAddMonObj.add_comm]

/-- `AddGrpObj` instance on `D.glued`. -/
instance instAddGrpObj : AddGrpObj D.glued where
  neg := D.gluedNeg
  left_neg := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    have h0 : F.map D.gluedZero = D.localZero i := D.pullback_map_glueOverOfRestrict D.localZero _ i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hn : F.map D.gluedNeg = D.localNeg i := D.pullback_map_glueOverOfRestrict D.localNeg _ i
    change F.map (lift D.gluedNeg (𝟙 D.glued) ≫ D.gluedAdd) = F.map (toUnit D.glued ≫ D.gluedZero)
    rw [← cancel_mono e.hom, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, ha, h0, localAdd, localZero, F, e, Iso.inv_hom_id, Category.comp_id]
    have hfst : (Functor.Monoidal.μIso F D.glued D.glued).inv ≫ fst (F.obj D.glued) (F.obj D.glued) =
        F.map (fst D.glued D.glued) := by
      rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
    have hsnd : (Functor.Monoidal.μIso F D.glued D.glued).inv ≫ snd (F.obj D.glued) (F.obj D.glued) =
        F.map (snd D.glued D.glued) := by
      rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
    have hlift : F.map (lift D.gluedNeg (𝟙 D.glued)) ≫ (Functor.Monoidal.μIso F D.glued D.glued).inv =
        lift (F.map D.gluedNeg) (𝟙 (F.obj D.glued)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, hfst, ← Functor.map_comp, lift_fst, lift_fst]
      · rw [Category.assoc, hsnd, ← Functor.map_comp, lift_snd, lift_snd,
          CategoryTheory.Functor.map_id]
    have hunit : F.map (toUnit D.glued) ≫ (Functor.Monoidal.εIso F).inv = toUnit (F.obj D.glued) :=
      Subsingleton.elim _ _
    rw [reassoc_of% hlift, reassoc_of% hunit, hn]
    simp only [localNeg, CartesianMonoidalCategory.lift_map_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp, F]
    have hcomp : lift ((D.pullbackIso i).hom ≫ AddGrpObj.neg) (D.pullbackIso i).hom =
        (D.pullbackIso i).hom ≫ lift AddGrpObj.neg (𝟙 (D.A i)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hcomp, Category.assoc, AddGrpObj.left_neg, ← Category.assoc]
    have htu : (D.pullbackIso i).hom ≫ toUnit (D.A i) = toUnit (F.obj D.glued) := Subsingleton.elim _ _
    rw [htu]
  right_neg := by
    refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
    let F := Over.pullback (U i).ι
    let e := D.pullbackIso i
    have h0 : F.map D.gluedZero = D.localZero i := D.pullback_map_glueOverOfRestrict D.localZero _ i
    have ha : F.map D.gluedAdd = D.localAdd i := D.pullback_map_glueOverOfRestrict D.localAdd _ i
    have hn : F.map D.gluedNeg = D.localNeg i := D.pullback_map_glueOverOfRestrict D.localNeg _ i
    change F.map (lift (𝟙 D.glued) D.gluedNeg ≫ D.gluedAdd) = F.map (toUnit D.glued ≫ D.gluedZero)
    rw [← cancel_mono e.hom, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, ha, h0, localAdd, localZero, F, e, Iso.inv_hom_id, Category.comp_id]
    have hfst : (Functor.Monoidal.μIso F D.glued D.glued).inv ≫ fst (F.obj D.glued) (F.obj D.glued) =
        F.map (fst D.glued D.glued) := by
      rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
    have hsnd : (Functor.Monoidal.μIso F D.glued D.glued).inv ≫ snd (F.obj D.glued) (F.obj D.glued) =
        F.map (snd D.glued D.glued) := by
      rw [Iso.inv_comp_eq]; simp [Functor.Monoidal.μIso]
    have hlift : F.map (lift (𝟙 D.glued) D.gluedNeg) ≫ (Functor.Monoidal.μIso F D.glued D.glued).inv =
        lift (𝟙 (F.obj D.glued)) (F.map D.gluedNeg) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, hfst, ← Functor.map_comp, lift_fst, lift_fst,
          CategoryTheory.Functor.map_id]
      · rw [Category.assoc, hsnd, ← Functor.map_comp, lift_snd, lift_snd]
    have hunit : F.map (toUnit D.glued) ≫ (Functor.Monoidal.εIso F).inv = toUnit (F.obj D.glued) :=
      Subsingleton.elim _ _
    rw [reassoc_of% hlift, reassoc_of% hunit, hn]
    simp only [localNeg, CartesianMonoidalCategory.lift_map_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp, F]
    have hcomp : lift (D.pullbackIso i).hom ((D.pullbackIso i).hom ≫ AddGrpObj.neg) =
        (D.pullbackIso i).hom ≫ lift (𝟙 (D.A i)) AddGrpObj.neg := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hcomp, Category.assoc, AddGrpObj.right_neg, ← Category.assoc]
    have htu : (D.pullbackIso i).hom ≫ toUnit (D.A i) = toUnit (F.obj D.glued) := Subsingleton.elim _ _
    rw [htu]

/-- For each `i`, the restriction isomorphism `(Over.pullback (U i).ι).obj D.glued ≅ D.A i` is a
group-scheme isomorphism. -/
instance instIsAddMonHom_pullbackIso (i : J) : IsAddMonHom (D.pullbackIso i).hom where
  zero_hom := by
    have h0 : (Over.pullback (U i).ι).map D.gluedZero = D.localZero i :=
      D.pullback_map_glueOverOfRestrict D.localZero _ i
    unfold pullbackAddObj
    change (Functor.Monoidal.εIso (Over.pullback (U i).ι)).hom ≫
      (Over.pullback (U i).ι).map D.gluedZero ≫ (D.pullbackIso i).hom = AddMonObj.zero
    rw [h0]
    simp [localZero]
  add_hom := by
    have ha : (Over.pullback (U i).ι).map D.gluedAdd = D.localAdd i :=
      D.pullback_map_glueOverOfRestrict D.localAdd _ i
    unfold pullbackAddObj
    change (Functor.Monoidal.μIso (Over.pullback (U i).ι) D.glued D.glued).hom ≫
      (Over.pullback (U i).ι).map D.gluedAdd ≫ (D.pullbackIso i).hom =
      ((D.pullbackIso i).hom ⊗ₘ (D.pullbackIso i).hom) ≫ AddMonObj.add
    rw [ha]
    simp [localAdd]

/-- For each `i`, composing with `D.ι i` is additive on `T`-points. -/
lemma map_add_comp_ι (i : J) {T : Over (U i : Scheme.{0})} (x y : T ⟶ D.A i) :
    (Over.map (U i).ι).map (x + y) ≫ D.ι i =
      (Over.map (U i).ι).map x ≫ D.ι i + (Over.map (U i).ι).map y ≫ D.ι i := by
  let e_adj : ((Over.map (U i).ι).obj T ⟶ D.glued) ≃ (T ⟶ (Over.pullback (U i).ι).obj D.glued) :=
    (Over.mapPullbackAdj (U i).ι).homEquiv T D.glued
  have h_adj_add (u v : (Over.map (U i).ι).obj T ⟶ D.glued) :
      e_adj (u + v) = e_adj u + e_adj v := by
    unfold pullbackAddObj
    simp [e_adj, Adjunction.homEquiv, Functor.map_add', comp_add]
  have h_counit_add : ∀ a b : T ⟶ (Over.pullback (U i).ι).obj D.glued,
      e_adj.symm (a + b) = e_adj.symm a + e_adj.symm b :=
    (AddEquiv.mk e_adj h_adj_add).symm.map_add
  have h_eq (z : T ⟶ D.A i) :
      (Over.map (U i).ι).map z ≫ D.ι i = e_adj.symm (z ≫ (D.pullbackIso i).inv) := by
    ext1
    simp [e_adj, Over.mapPullbackAdj, D.pullbackIso_inv_fst]
  rw [h_eq (x + y), h_eq x, h_eq y, add_comp]
  exact h_counit_add (x ≫ (D.pullbackIso i).inv) (y ≫ (D.pullbackIso i).inv)

/-- For each `i`, `D.ι i : (Over.map (U i).ι).obj (D.A i) ⟶ D.glued` is a group base change. -/
lemma isGroupBaseChange (i : J) : IsGroupBaseChange (R := ℤ) (U i).ι (D.ι i) where
  isPullback := (D.isPullback i).flip
  linear {T} := by
    let fHom : (T ⟶ D.A i) →+ ((Over.map (U i).ι).obj T ⟶ D.glued) :=
      AddMonoidHom.mk' (fun z ↦ (Over.map (U i).ι).map z ≫ D.ι i) (D.map_add_comp_ι i)
    exact { map_add := D.map_add_comp_ι i, map_smul := fun n x ↦ fHom.map_zsmul n x }

/-- **Zariski Gluing of Abelian Schemes:** `D.glued` is a global abelian scheme over `S`. -/
instance instIsAbelianScheme : IsAbelianScheme D.glued where
  toAddObj := inferInstance
  toSmooth := D.smooth_glued fun i ↦ inferInstance
  toIsProper := D.isProper_glued fun i ↦ inferInstance
  nsmul_surjective m hm := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨(i : J), y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    obtain ⟨z, hz⟩ := (IsAbelianScheme.nsmul_surjective (A := D.A i) m hm).surj y
    refine ⟨(D.ι i).left z, ?_⟩
    have hcomm := (D.isGroupBaseChange i).nsmul_id_comp m
    change (m • 𝟙 D.glued).left ((D.ι i).left z) = (D.ι i).left y
    rw [← hz, ← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]

/-! ## Section 4: Gluing `ModuleObj O` (`O`-actions on abelian schemes) -/

section ModuleAction

variable {O : Type} [Ring O] [∀ i : J, ModuleObj O (D.A i)]
  (hlin : ∀ i j : J, IsLinear (R := O) (D.φ i j).hom)

/-- Transported endomorphism `c • 𝟙 (D.A i)` on `U i`. -/
def localEndo (c : O) (i : J) :
    (Over.pullback (U i).ι).obj D.glued ⟶ (Over.pullback (U i).ι).obj D.glued :=
  (D.pullbackIso i).hom ≫ (c • 𝟙 (D.A i)) ≫ (D.pullbackIso i).inv

/-- Helper: counit of `Over.mapPullbackAdj b` typed directly into `Y` (avoiding `𝟭`). -/
private abbrev overCounit {S₁ S₂ : Scheme.{0}} (b : S₁ ⟶ S₂) (Y : Over S₂) :
    (Over.map b).obj ((Over.pullback b).obj Y) ⟶ Y :=
  (Over.mapPullbackAdj b).counit.app Y

/-- Helper: counit naturality for `Over.mapPullbackAdj`, typed directly into `Y`. -/
private lemma map_pullback_counit_nat {S₁ S₂ : Scheme.{0}} (b : S₁ ⟶ S₂) {X Y : Over S₂}
    (z : X ⟶ Y) :
    (Over.map b).map ((Over.pullback b).map z) ≫ overCounit b Y = overCounit b X ≫ z :=
  (Over.mapPullbackAdj b).counit.naturality z

/-- Helper: `Over.pullback b` maps `c • 𝟙 A` to `c • 𝟙 ((Over.pullback b).obj A)`. -/
private lemma pullback_map_smul_id {S₁ S₂ : Scheme.{0}} (b : S₁ ⟶ S₂) (A : Over S₂) [AddObj A]
    [ModuleObj O A] (c : O) :
    (Over.pullback b).map (c • 𝟙 A) = c • 𝟙 ((Over.pullback b).obj A) := by
  have hc := New.Variety.isGroupBaseChange_counit (O := O) (A := A) b
  apply hc.pointEquiv.injective
  rw [hc.pointEquiv.map_smul]
  change (Over.map b).map ((Over.pullback b).map (c • 𝟙 A)) ≫ overCounit b A =
    c • ((Over.map b).map (𝟙 _) ≫ overCounit b A)
  rw [map_pullback_counit_nat, CategoryTheory.Functor.map_id, Category.id_comp,
      ModuleObj.comp_smul, Category.comp_id]

/-- Glued endomorphism `D.glued ⟶ D.glued` for `c : O`. -/
def gluedEndo (c : O) : D.glued ⟶ D.glued :=
  D.glueOverOfRestrict (D.localEndo c) fun i j ↦ by
    let e_i := (overPullbackTrans D.glued (inf_le_left : U i ⊓ U j ≤ U i)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))).map (D.pullbackIso i).hom
    let e_j := (overPullbackTrans D.glued (inf_le_right : U i ⊓ U j ≤ U j)).hom ≫
      (Over.pullback (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))).map (D.pullbackIso j).hom
    have heq : e_i ≫ (D.φ i j).hom = e_j := D.pullbackIso_compat i j
    have : IsLinear (R := O) (D.φ i j).hom := hlin i j
    have hcomm : (c • 𝟙 (overRestrict (D.A i) (inf_le_left : U i ⊓ U j ≤ U i))) ≫ (D.φ i j).hom =
        (D.φ i j).hom ≫ (c • 𝟙 (overRestrict (D.A j) (inf_le_right : U i ⊓ U j ≤ U j))) := by
      rw [IsLinear.smul_id_comp, ModuleObj.comp_smul, Category.comp_id]
    rw [← cancel_mono e_j]
    calc ((overPullbackTrans D.glued inf_le_left).hom ≫
            (Over.pullback (S.homOfLE inf_le_left)).map (D.localEndo c i) ≫
            (overPullbackTrans D.glued inf_le_left).inv) ≫ e_j
        = e_i ≫ (Over.pullback (S.homOfLE inf_le_left)).map (c • 𝟙 (D.A i)) ≫ (D.φ i j).hom := by
            rw [← heq]
            simp only [Category.assoc, e_i, Iso.inv_hom_id_assoc]
            rw [← Category.assoc ((Over.pullback (S.homOfLE inf_le_left)).map (D.localEndo c i)),
                ← Functor.map_comp]
            have hloc : D.localEndo c i ≫ (D.pullbackIso i).hom =
                (D.pullbackIso i).hom ≫ (c • 𝟙 (D.A i)) := by
              simp [localEndo]
            rw [hloc, Functor.map_comp, Category.assoc]
      _ = e_i ≫ (c • 𝟙 _) ≫ (D.φ i j).hom := by rw [pullback_map_smul_id]
      _ = e_i ≫ (D.φ i j).hom ≫ (c • 𝟙 _) := by rw [hcomm]
      _ = e_j ≫ (c • 𝟙 _) := by rw [← Category.assoc, heq]
      _ = ((overPullbackTrans D.glued inf_le_right).hom ≫
            (Over.pullback (S.homOfLE inf_le_right)).map (D.localEndo c j) ≫
            (overPullbackTrans D.glued inf_le_right).inv) ≫ e_j := by
            simp only [Category.assoc, e_j, Iso.inv_hom_id_assoc]
            rw [← Functor.map_comp]
            have hloc : D.localEndo c j ≫ (D.pullbackIso j).hom =
                (D.pullbackIso j).hom ≫ (c • 𝟙 (D.A j)) := by
              simp [localEndo]
            rw [hloc, Functor.map_comp, pullback_map_smul_id]

lemma pullback_map_gluedEndo (c : O) (i : J) :
    (Over.pullback (U i).ι).map (D.gluedEndo hlin c) = D.localEndo c i :=
  D.pullback_map_glueOverOfRestrict (D.localEndo c) _ i

lemma gluedEndo_isAdditive (c : O) : IsAdditive (D.gluedEndo hlin c) := by
  apply isAdditive_of_universal
  refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
  let F := Over.pullback (U i).ι
  have h_add_map {T : Over S} (x y : T ⟶ D.glued) :
      F.map (x + y) = F.map x + F.map y := by
    have hc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := D.glued) (U i).ι
    apply hc.pointEquiv.injective
    rw [hc.pointEquiv.map_add]
    change (Over.map (U i).ι).map (F.map (x + y)) ≫ overCounit (U i).ι D.glued =
      (Over.map (U i).ι).map (F.map x) ≫ overCounit (U i).ι D.glued +
      (Over.map (U i).ι).map (F.map y) ≫ overCounit (U i).ι D.glued
    rw [map_pullback_counit_nat, map_pullback_counit_nat, map_pullback_counit_nat, comp_add]
  rw [Functor.map_comp, h_add_map, h_add_map, Functor.map_comp, Functor.map_comp,
      D.pullback_map_gluedEndo hlin c i]
  have : IsAdditive (D.localEndo c i) := by
    unfold localEndo
    have : IsAdditive (D.pullbackIso i).hom := inferInstance
    have : IsAdditive (D.pullbackIso i).inv := inferInstance
    have : IsAdditive (c • 𝟙 (D.A i)) := inferInstance
    infer_instance
  rw [add_comp]

lemma gluedEndo_one : D.gluedEndo hlin 1 = 𝟙 D.glued := by
  refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
  rw [D.pullback_map_gluedEndo hlin 1 i, CategoryTheory.Functor.map_id]
  simp [localEndo]

lemma gluedEndo_zero : D.gluedEndo hlin 0 = 0 := by
  refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
  rw [D.pullback_map_gluedEndo hlin 0 i]
  have h0 : (Over.pullback (U i).ι).map (0 : D.glued ⟶ D.glued) = 0 := by
    have hc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := D.glued) (U i).ι
    apply hc.pointEquiv.injective
    rw [map_zero]
    change (Over.map (U i).ι).map ((Over.pullback (U i).ι).map (0 : D.glued ⟶ D.glued)) ≫
      overCounit (U i).ι D.glued = 0
    rw [map_pullback_counit_nat, comp_zero]
  rw [h0]
  simp [localEndo, comp_zero, AddMonObj.zero_comp]

lemma gluedEndo_add (a b : O) : D.gluedEndo hlin (a + b) = D.gluedEndo hlin a + D.gluedEndo hlin b := by
  refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
  have h_add_map (x y : D.glued ⟶ D.glued) :
      (Over.pullback (U i).ι).map (x + y) =
        (Over.pullback (U i).ι).map x + (Over.pullback (U i).ι).map y := by
    have hc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := D.glued) (U i).ι
    apply hc.pointEquiv.injective
    rw [hc.pointEquiv.map_add]
    change (Over.map (U i).ι).map ((Over.pullback (U i).ι).map (x + y)) ≫ overCounit (U i).ι D.glued =
      (Over.map (U i).ι).map ((Over.pullback (U i).ι).map x) ≫ overCounit (U i).ι D.glued +
      (Over.map (U i).ι).map ((Over.pullback (U i).ι).map y) ≫ overCounit (U i).ι D.glued
    rw [map_pullback_counit_nat, map_pullback_counit_nat, map_pullback_counit_nat, comp_add]
  rw [h_add_map, D.pullback_map_gluedEndo hlin (a + b) i, D.pullback_map_gluedEndo hlin a i,
      D.pullback_map_gluedEndo hlin b i]
  have : IsAdditive (D.pullbackIso i).inv := inferInstance
  simp [localEndo, add_smul, comp_add, add_comp]

lemma gluedEndo_mul (a b : O) : D.gluedEndo hlin (a * b) = D.gluedEndo hlin b ≫ D.gluedEndo hlin a := by
  refine hom_ext_of_opensCover U D.hU _ _ fun i ↦ ?_
  rw [Functor.map_comp, D.pullback_map_gluedEndo hlin (a * b) i, D.pullback_map_gluedEndo hlin b i,
      D.pullback_map_gluedEndo hlin a i]
  simp only [localEndo, Category.assoc, Iso.inv_hom_id_assoc]
  have hm : (a * b) • 𝟙 (D.A i) = (b • 𝟙 (D.A i)) ≫ (a • 𝟙 (D.A i)) := by
    rw [mul_smul, ModuleObj.comp_smul, Category.comp_id]
  rw [hm, Category.assoc]

/-- Glued `ModuleObj O` structure on `D.glued`. -/
@[instance_reducible]
def gluedModuleObj : ModuleObj O D.glued where
  homModule T :=
    { smul c x := x ≫ D.gluedEndo hlin c
      one_smul x := by change x ≫ D.gluedEndo hlin 1 = x; rw [D.gluedEndo_one hlin, Category.comp_id]
      mul_smul a b x := by
        change x ≫ D.gluedEndo hlin (a * b) = (x ≫ D.gluedEndo hlin b) ≫ D.gluedEndo hlin a
        rw [D.gluedEndo_mul hlin, Category.assoc]
      smul_zero c := by
        have := D.gluedEndo_isAdditive hlin c
        change (0 : T ⟶ D.glued) ≫ D.gluedEndo hlin c = 0
        exact AddMonObj.zero_comp _
      smul_add c x y := by
        have := D.gluedEndo_isAdditive hlin c
        change (x + y) ≫ D.gluedEndo hlin c = x ≫ D.gluedEndo hlin c + y ≫ D.gluedEndo hlin c
        exact add_comp x y _
      add_smul a b x := by
        change x ≫ D.gluedEndo hlin (a + b) = x ≫ D.gluedEndo hlin a + x ≫ D.gluedEndo hlin b
        rw [D.gluedEndo_add hlin, comp_add]
      zero_smul x := by
        change x ≫ D.gluedEndo hlin 0 = 0
        rw [D.gluedEndo_zero hlin, comp_zero] }
  comp_smul a c x := by
    change a ≫ (x ≫ D.gluedEndo hlin c) = (a ≫ x) ≫ D.gluedEndo hlin c
    rw [Category.assoc]

/-- Under `D.gluedModuleObj hlin`, each restriction `D.ι i` is an `O`-linear group base change. -/
lemma isGroupBaseChange_of_moduleObj (i : J) :
    letI : ModuleObj O D.glued := D.gluedModuleObj hlin
    IsGroupBaseChange (R := O) (U i).ι (D.ι i) := by
  let _ : ModuleObj O D.glued := D.gluedModuleObj hlin
  refine { isPullback := (D.isPullback i).flip, linear := fun {T} ↦ ?_ }
  refine { map_add := D.map_add_comp_ι i, map_smul := fun c x ↦ ?_ }
  change (Over.map (U i).ι).map (c • x) ≫ D.ι i = ((Over.map (U i).ι).map x ≫ D.ι i) ≫ D.gluedEndo hlin c
  have hι : (Over.map (U i).ι).map (c • 𝟙 (D.A i)) ≫ D.ι i = D.ι i ≫ D.gluedEndo hlin c := by
    ext1
    have hpb : ((Over.pullback (U i).ι).map (D.gluedEndo hlin c)).left = (D.localEndo c i).left :=
      congrArg CommaMorphism.left (D.pullback_map_gluedEndo hlin c i)
    have hfst : (D.pullbackIso i).inv.left ≫ pullback.fst D.glued.hom (U i).ι = (D.ι i).left :=
      D.pullbackIso_inv_fst i
    have hnat : ((Over.pullback (U i).ι).map (D.gluedEndo hlin c)).left ≫
        pullback.fst D.glued.hom (U i).ι =
        pullback.fst D.glued.hom (U i).ι ≫ (D.gluedEndo hlin c).left := by
      simp [Over.pullback]
    calc (c • 𝟙 (D.A i)).left ≫ (D.ι i).left
        = (D.pullbackIso i).inv.left ≫ (D.localEndo c i).left ≫
            pullback.fst D.glued.hom (U i).ι := by
            simp [localEndo, D.pullbackIso_inv_fst]
      _ = (D.pullbackIso i).inv.left ≫
            ((Over.pullback (U i).ι).map (D.gluedEndo hlin c)).left ≫
            pullback.fst D.glued.hom (U i).ι := by rw [hpb]
      _ = (D.ι i).left ≫ (D.gluedEndo hlin c).left := by rw [hnat, ← Category.assoc, hfst]
  have hx : c • x = x ≫ (c • 𝟙 (D.A i)) := by rw [ModuleObj.comp_smul, Category.comp_id]
  rw [hx, Functor.map_comp, Category.assoc, hι, ← Category.assoc]

end ModuleAction

end AbelianGlueData

/-! ## Section 5: Dedekind-base star-gluing (`Spec R` for any `[IsDedekindDomain R]`) -/

namespace DedekindSpec

variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- Over a Dedekind domain `R`, every nonzero element belongs to only finitely many prime ideals. -/
lemma finite_setOf_mem_primeSpectrum {r : R} (hr : r ≠ 0) :
    {p : PrimeSpectrum R | r ∈ p.asIdeal}.Finite := by
  let I : Ideal R := Ideal.span {r}
  have hI : I ≠ 0 := by
    intro h
    have hr0 : r ∈ (⊥ : Ideal R) := by
      rw [← Ideal.zero_eq_bot, ← h]
      exact Ideal.subset_span (Set.mem_singleton r)
    exact hr (Ideal.mem_bot.mp hr0)
  have hsub : PrimeSpectrum.asIdeal '' {p : PrimeSpectrum R | r ∈ p.asIdeal} ⊆
      ↑(UniqueFactorizationMonoid.factors I).toFinset := by
    rintro _ ⟨p, hp, rfl⟩
    have hle : I ≤ p.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hp_ne : p.asIdeal ≠ ⊥ := fun h0 ↦ hr (Ideal.mem_bot.mp (h0 ▸ hp))
    have hprime : Prime p.asIdeal := Ideal.prime_of_isPrime hp_ne p.isPrime
    have hdvd : p.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hle
    obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hI hprime.irreducible hdvd
    have hqp : q = p.asIdeal := le_antisymm (Ideal.dvd_iff_le.mp hq_assoc.dvd)
      (Ideal.dvd_iff_le.mp hq_assoc.symm.dvd)
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (hqp ▸ hq_mem))
  have hfin_img : (PrimeSpectrum.asIdeal '' {p : PrimeSpectrum R | r ∈ p.asIdeal}).Finite :=
    (UniqueFactorizationMonoid.factors I).toFinset.finite_toSet.subset hsub
  exact hfin_img.of_finite_image (fun p _ q _ h ↦ PrimeSpectrum.ext h)

/-- Over a Dedekind domain `R`, every nonempty open subset `W` of `Spec R` has finite complement,
and every point in `Wᶜ` is a closed point. -/
lemma finite_compl_and_closed_of_isOpen_nonempty
    (W : (Spec (CommRingCat.of R)).Opens) (hW : (W : Set (Spec (CommRingCat.of R))).Nonempty) :
    (W : Set (Spec (CommRingCat.of R)))ᶜ.Finite ∧
      ∀ x ∈ (W : Set (Spec (CommRingCat.of R)))ᶜ, IsClosed ({x} : Set (Spec (CommRingCat.of R))) := by
  change (W.carrierᶜ : Set (PrimeSpectrum R)).Finite ∧
    ∀ x : PrimeSpectrum R, x ∈ W.carrierᶜ → IsClosed ({x} : Set (PrimeSpectrum R))
  obtain ⟨x₀, hx₀⟩ := hW
  have hopen : IsOpen (W.carrier : Set (PrimeSpectrum R)) := W.isOpen
  obtain ⟨U_b, hU_b_mem, hx₀_in, hU_b_sub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx₀ hopen
  obtain ⟨r, rfl⟩ := hU_b_mem
  have hr : r ≠ 0 := by
    intro h0
    have : r ∉ x₀.asIdeal := hx₀_in
    exact this (h0 ▸ x₀.asIdeal.zero_mem)
  have hcompl_sub : W.carrierᶜ ⊆ {p : PrimeSpectrum R | r ∈ p.asIdeal} := by
    intro p hp
    by_contra hrp
    exact hp (hU_b_sub hrp)
  refine ⟨(finite_setOf_mem_primeSpectrum hr).subset hcompl_sub, fun p hp ↦ ?_⟩
  have hrp : r ∈ p.asIdeal := hcompl_sub hp
  have hp_ne : p.asIdeal ≠ ⊥ := fun h0 ↦ hr (Ideal.mem_bot.mp (h0 ▸ hrp))
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr (p.isPrime.isMaximal hp_ne)

/-- Over a Dedekind domain `R`, EVERY subset `V` of `Spec R` containing a nonempty open subset `W`
is open. -/
lemma isOpen_of_subset_nonempty_open
    (W : (Spec (CommRingCat.of R)).Opens) (hW : (W : Set (Spec (CommRingCat.of R))).Nonempty)
    {V : Set (Spec (CommRingCat.of R))} (hWV : (W : Set (Spec (CommRingCat.of R))) ⊆ V) :
    IsOpen V := by
  obtain ⟨hfin, hcl⟩ := finite_compl_and_closed_of_isOpen_nonempty W hW
  have hsub : Vᶜ ⊆ (W : Set (Spec (CommRingCat.of R)))ᶜ := Set.compl_subset_compl.mpr hWV
  have hVfin : Vᶜ.Finite := hfin.subset hsub
  rw [← isClosed_compl_iff]
  have hunion : Vᶜ = ⋃ x ∈ Vᶜ, ({x} : Set (Spec (CommRingCat.of R))) := by ext x; simp
  rw [hunion]
  exact hVfin.isClosed_biUnion fun x hx ↦ hcl x (hsub hx)

end DedekindSpec

section LinearHelpers

variable {S : Scheme.{0}} {O : Type} [Ring O]

private lemma isLinear_comp {A B C : Over S} [AddObj A] [AddObj B] [AddObj C]
    [ModuleObj O A] [ModuleObj O B] [ModuleObj O C]
    (f : A ⟶ B) (g : B ⟶ C) [IsLinear (R := O) f] [IsLinear (R := O) g] :
    IsLinear (R := O) (f ≫ g) where
  zero_hom := by rw [← Category.assoc, IsAddMonHom.zero_hom, IsAddMonHom.zero_hom]
  add_hom := by
    rw [← Category.assoc, IsAddMonHom.add_hom, Category.assoc, IsAddMonHom.add_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  smul_id_comp c := by
    rw [← Category.assoc, IsLinear.smul_id_comp, IsLinear.smul_comp]

private lemma isLinear_inv {A B : Over S} [AddObj A] [AddObj B]
    [ModuleObj O A] [ModuleObj O B] (e : A ≅ B) [IsLinear (R := O) e.hom] :
    IsLinear (R := O) e.inv := by
  have : IsAdditive e.inv := inferInstance
  refine { toIsAddMonHom := inferInstance, smul_id_comp := fun c ↦ ?_ }
  rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsLinear.smul_comp, Iso.inv_hom_id]

private lemma overRestrictTrans_isLinear {U V W : S.Opens} (A : Over (U : Scheme.{0}))
    [AddObj A] [ModuleObj O A] (h₁ : V ≤ U) (h₂ : W ≤ V) :
    IsLinear (R := O) (overRestrictTrans A h₁ h₂).hom := by
  have h1 := New.Variety.isGroupBaseChange_counit (O := O) (A := A) (S.homOfLE (h₂.trans h₁))
  have h2 := New.Variety.isGroupBaseChange_counit (O := O) (A := A) (S.homOfLE h₁)
  have h3 := New.Variety.isGroupBaseChange_counit (O := O) (A := overRestrict A h₁) (S.homOfLE h₂)
  let i_eq (T : Over (W : Scheme.{0})) :
      (Over.map (S.homOfLE (h₂.trans h₁))).obj T ⟶
        (Over.map (S.homOfLE h₁)).obj ((Over.map (S.homOfLE h₂)).obj T) :=
    Over.homMk (𝟙 T.left) (by simp [Over.map, Scheme.homOfLE_homOfLE])
  have h_pt (T : Over (W : Scheme.{0})) (x : T ⟶ overRestrict (overRestrict A h₁) h₂) :
      h1.pointEquiv (x ≫ (overRestrictTrans A h₁ h₂).hom) =
        i_eq T ≫ h2.pointEquiv (h3.pointEquiv x) := by
    ext1
    simp [i_eq, IsGroupBaseChange.pointEquiv_apply, overRestrictTrans, Over.mapPullbackAdj]
  have h_add : IsAdditive (overRestrictTrans A h₁ h₂).hom := by
    apply isAdditive_of_universal
    apply h1.pointEquiv.injective
    rw [h1.pointEquiv.map_add, h_pt, h_pt, h_pt, h3.pointEquiv.map_add, h2.pointEquiv.map_add,
        comp_add]
  refine { toIsAddMonHom := h_add, smul_id_comp := fun c ↦ ?_ }
  apply h1.pointEquiv.injective
  rw [h1.pointEquiv.map_smul, h_pt, ← Category.id_comp (overRestrictTrans A h₁ h₂).hom, h_pt,
      h3.pointEquiv.map_smul, h2.pointEquiv.map_smul, ModuleObj.comp_smul]

private lemma pullback_map_isLinear {S₁ S₂ : Scheme.{0}} (b : S₁ ⟶ S₂) {A B : Over S₂}
    [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    (f : A ⟶ B) [IsLinear (R := O) f] :
    IsLinear (R := O) ((Over.pullback b).map f) := by
  have hA := New.Variety.isGroupBaseChange_counit (O := O) (A := A) b
  have hB := New.Variety.isGroupBaseChange_counit (O := O) (A := B) b
  have h_pt {T : Over S₁} (x : T ⟶ (Over.pullback b).obj A) :
      hB.pointEquiv (x ≫ (Over.pullback b).map f) = hA.pointEquiv x ≫ f := by
    change (Over.map b).map (x ≫ (Over.pullback b).map f) ≫ AbelianGlueData.overCounit b B =
      ((Over.map b).map x ≫ AbelianGlueData.overCounit b A) ≫ f
    rw [Functor.map_comp, Category.assoc, AbelianGlueData.map_pullback_counit_nat, Category.assoc]
  have h_add : IsAdditive ((Over.pullback b).map f) := by
    apply isAdditive_of_universal
    apply hB.pointEquiv.injective
    rw [hB.pointEquiv.map_add, h_pt, h_pt, h_pt, hA.pointEquiv.map_add, add_comp]
  refine { toIsAddMonHom := h_add, smul_id_comp := fun c ↦ ?_ }
  apply hB.pointEquiv.injective
  rw [hB.pointEquiv.map_smul, h_pt, ← Category.id_comp ((Over.pullback b).map f), h_pt,
      hA.pointEquiv.map_smul, IsLinear.smul_comp]

private lemma overRestrictMap_isLinear {U₁ U₂ V W : S.Opens} {A : Over (U₁ : Scheme.{0})}
    {B : Over (U₂ : Scheme.{0})} [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    {h₁ : V ≤ U₁} {h₂ : V ≤ U₂} (f : overRestrict A h₁ ⟶ overRestrict B h₂)
    [IsLinear (R := O) f] (hWV : W ≤ V) :
    IsLinear (R := O) (overRestrictMap f hWV) := by
  unfold overRestrictMap
  have := overRestrictTrans_isLinear (O := O) A h₁ hWV
  have := isLinear_inv (O := O) (overRestrictTrans A h₁ hWV)
  have := pullback_map_isLinear (O := O) (S.homOfLE hWV) f
  have := overRestrictTrans_isLinear (O := O) B h₂ hWV
  have := isLinear_comp (O := O) ((Over.pullback (S.homOfLE hWV)).map f) (overRestrictTrans B h₂ hWV).hom
  exact isLinear_comp (O := O) (overRestrictTrans A h₁ hWV).inv _

end LinearHelpers

/-- **Global Abelian Scheme over a Dedekind Base from Local Models (zero Néron uniqueness):**
Let `R` be a Dedekind domain (in particular `𝓞 K` for any number field `K`), `S = Spec R`, and `O`
a ring (e.g. `ℤ`, or `𝓞 E` for CM abelian schemes). Suppose:
1. On a nonempty open `U₀ ⊆ S`, there is an abelian scheme `A₀` with `O`-action;
2. For each of the (automatically finitely many) closed points `w ∉ U₀`, there exist an open
   neighborhood `U_w ∋ w`, an abelian scheme `A_w / U_w` with `O`-action, a nonempty open
   `W_w ≤ U_w ⊓ U₀`, and an `O`-linear group-scheme isomorphism `ψ_w : A_w|_{W_w} ≅ A₀|_{W_w}`.

Then there exists a **global abelian scheme** `G : Over (Spec (CommRingCat.of R))` with
`[IsAbelianScheme G]` and `[ModuleObj O G]` together with an `O`-linear group-scheme isomorphism
`(Over.pullback U₀.ι).obj G ≅ A₀` over `U₀` (hence matching the generic fibre of `A₀` over
`Spec (FractionRing R)`). -/
theorem exists_global_abelianScheme_of_local_models
    {R : Type} [CommRing R] [IsDedekindDomain R]
    {O : Type} [Ring O]
    (U₀ : (Spec (CommRingCat.of R)).Opens)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (U_loc : ∀ _w : {x : Spec (CommRingCat.of R) // x ∉ U₀}, (Spec (CommRingCat.of R)).Opens)
    (hw_mem : ∀ w, w.1 ∈ U_loc w)
    (A_loc : ∀ w, Over (U_loc w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A_loc w)] [∀ w, ModuleObj O (A_loc w)]
    (W_loc : ∀ _w : {x : Spec (CommRingCat.of R) // x ∉ U₀}, (Spec (CommRingCat.of R)).Opens)
    (hW_ne : ∀ w, (W_loc w : Set (Spec (CommRingCat.of R))).Nonempty)
    (hW_le_loc : ∀ w, W_loc w ≤ U_loc w)
    (hW_le_zero : ∀ w, W_loc w ≤ U₀)
    (ψ : ∀ w, overRestrict (A_loc w) (hW_le_loc w) ≅ overRestrict A₀ (hW_le_zero w))
    (hψ_lin : ∀ w, IsLinear (R := O) (ψ w).hom) :
    ∃ (G : Over (Spec (CommRingCat.of R))) (_ : IsAbelianScheme G) (_ : ModuleObj O G),
      ∃ (e₀ : (Over.pullback U₀.ι).obj G ≅ A₀), IsLinear (R := O) e₀.hom := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of R)
  let Bad := {x : S // x ∉ U₀}
  let J := Option Bad
  let U' : J → S.Opens
    | none => U₀
    | some w => ⟨(W_loc w : Set S) ∪ {w.1},
        DedekindSpec.isOpen_of_subset_nonempty_open (W_loc w) (hW_ne w) Set.subset_union_left⟩
  have hU'_le_loc (w : Bad) : U' (some w) ≤ U_loc w := by
    intro x hx
    rcases hx with hxW | rfl
    · exact hW_le_loc w hxW
    · exact hw_mem w
  have hU'_cover : ⨆ i : J, U' i = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ U₀
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, hx⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨x, hx⟩, Or.inr rfl⟩
  have hU'_inter_zero (w : Bad) : U' (some w) ⊓ U₀ = W_loc w := by
    ext x
    constructor
    · rintro ⟨hxW | rfl, hx0⟩
      · exact hxW
      · exact False.elim (w.2 hx0)
    · intro hxW
      exact ⟨Or.inl hxW, hW_le_zero w hxW⟩
  have hU'_inter_le_zero {i j : J} (hne : i ≠ j) : U' i ⊓ U' j ≤ U₀ := by
    intro x ⟨hxi, hxj⟩
    cases i with
    | none => exact hxi
    | some w₁ =>
      cases j with
      | none => exact hxj
      | some w₂ =>
        rcases hxi with hxW₁ | rfl
        · exact hW_le_zero w₁ hxW₁
        · rcases hxj with hxW₂ | hEq
          · exact hW_le_zero w₂ hxW₂
          · exact False.elim (hne (congrArg some (Subtype.ext hEq)))
  let A' : ∀ i : J, Over (U' i : Scheme.{0})
    | none => A₀
    | some w => overRestrict (A_loc w) (hU'_le_loc w)
  let instAb' : ∀ i : J, IsAbelianScheme (A' i)
    | none => inferInstance
    | some w =>
      { toAddObj := pullbackAddObj (S.homOfLE (hU'_le_loc w))
        toSmooth := inferInstance
        toIsProper := inferInstance
        nsmul_surjective m hm := by
          have hc := New.Variety.isGroupBaseChange_counit (O := O) (A := A_loc w) (S.homOfLE (hU'_le_loc w))
          have h_nsmul : (m • 𝟙 (overRestrict (A_loc w) (hU'_le_loc w))).left ≫
                pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w)) =
              pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w)) ≫ (m • 𝟙 (A_loc w)).left :=
            hc.nsmul_id_comp m
          have hsurj : Surjective (m • 𝟙 (A_loc w)).left := IsAbelianScheme.nsmul_surjective m hm
          have hpb : IsPullback (m • 𝟙 (overRestrict (A_loc w) (hU'_le_loc w))).left
              (pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w)))
              (pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w))) (m • 𝟙 (A_loc w)).left := by
            refine IsOpenImmersion.isPullback _ _ _ _ h_nsmul.symm ?_
            ext y
            constructor
            · intro hy
              change (m • 𝟙 (A_loc w)).left y ∈ Set.range (pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w))) at hy
              change y ∈ Set.range (pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w)))
              rw [Scheme.Pullback.range_fst, Set.mem_preimage] at hy ⊢
              have hw_hom : (A_loc w).hom ((m • 𝟙 (A_loc w)).left y) = (A_loc w).hom y := by
                rw [← Scheme.Hom.comp_apply]
                exact congrArg (fun f : (A_loc w).left ⟶ _ ↦ f y) (m • 𝟙 (A_loc w)).w
              rwa [hw_hom] at hy
            · rintro ⟨z, rfl⟩
              change (m • 𝟙 (A_loc w)).left ((pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w))) z) ∈
                Set.range (pullback.fst (A_loc w).hom (S.homOfLE (hU'_le_loc w)))
              rw [← Scheme.Hom.comp_apply, ← h_nsmul, Scheme.Hom.comp_apply]
              exact ⟨_, rfl⟩
          exact MorphismProperty.of_isPullback hpb.flip hsurj }
  let instMod' : ∀ i : J, ModuleObj O (A' i)
    | none => inferInstance
    | some w => inferInstance
  let starIso : ∀ (i : J) (V : S.Opens) (hV : V ≤ U' i ⊓ U₀),
      overRestrict (A' i) (hV.trans inf_le_left) ≅ overRestrict A₀ (hV.trans inf_le_right)
    | none, V, hV => Iso.refl (overRestrict A₀ (hV.trans inf_le_right))
    | some w, V, hV =>
      have hVW : V ≤ W_loc w := by rwa [← hU'_inter_zero w]
      (overRestrictTrans (A_loc w) (hU'_le_loc w) (hV.trans inf_le_left)) ≪≫
        overRestrictIso (ψ w) hVW
  have starIso_res : ∀ (i : J) (V W : S.Opens) (hV : V ≤ U' i ⊓ U₀) (hWV : W ≤ V),
      overRestrictMap (starIso i V hV).hom hWV = (starIso i W (hWV.trans hV)).hom := by
    intro i V W hV hWV
    cases i with
    | none =>
      dsimp only [starIso]
      exact overRestrictMap_id A₀ (hV.trans inf_le_right) hWV
    | some w =>
      ext1
      apply pullback.hom_ext
      · simp only [starIso, Iso.trans_hom, overRestrictMap_comp, Over.comp_left, Category.assoc,
          overRestrictIso]
        rw [overRestrictMap_left_fst, overRestrictMap_left_fst, overRestrictMap_left_fst]
        simp only [overRestrictTrans, Over.homMk_left]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc (pullback.lift _ _ _)]
        refine congrArg (· ≫ (ψ w).hom.left ≫ pullback.fst A₀.hom (S.homOfLE (hW_le_zero w))) ?_
        apply pullback.hom_ext
        · dsimp only [A', S]; simp [overRestrictMap, overRestrictTrans]
        · dsimp only [A', S]; simp [overRestrictMap, overRestrictTrans]
      · exact (overRestrictMap (starIso (some w) V hV).hom hWV).w.trans
          (starIso (some w) W (hWV.trans hV)).hom.w.symm
  have starIso_lin : ∀ (i : J) (V : S.Opens) (hV : V ≤ U' i ⊓ U₀),
      IsLinear (R := O) (starIso i V hV).hom := by
    intro i V hV
    cases i with
    | none =>
      dsimp only [starIso]
      exact { zero_hom := by simp, add_hom := by simp, smul_id_comp := fun c ↦ Category.comp_id _ }
    | some w =>
      dsimp only [starIso]
      have := hψ_lin w
      have := overRestrictTrans_isLinear (O := O) (A_loc w) (hU'_le_loc w) (hV.trans inf_le_left)
      have : IsLinear (R := O) (overRestrictIso (ψ w) (show V ≤ W_loc w by rw [← hU'_inter_zero w]; exact hV)).hom :=
        overRestrictMap_isLinear (O := O) (ψ w).hom (show V ≤ W_loc w by rw [← hU'_inter_zero w]; exact hV)
      exact isLinear_comp (O := O) _ _
  let φ' : ∀ i j : J,
      overRestrict (A' i) (inf_le_left : U' i ⊓ U' j ≤ U' i) ≅
      overRestrict (A' j) (inf_le_right : U' i ⊓ U' j ≤ U' j) := fun i j ↦
    if hij : i = j then
      hij ▸ Iso.refl (overRestrict (A' i) (inf_le_left : U' i ⊓ U' i ≤ U' i))
    else
      starIso i (U' i ⊓ U' j) (le_inf inf_le_left (hU'_inter_le_zero hij)) ≪≫
        (starIso j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij))).symm
  have hφ'_self (i : J) : (φ' i i).hom.left = 𝟙 _ := by
    simp [φ']
  have hφ'_lin (i j : J) : IsLinear (R := O) (φ' i j).hom := by
    by_cases hij : i = j
    · subst hij
      simp only [φ', ↓reduceDIte]
      exact { zero_hom := by simp, add_hom := by simp, smul_id_comp := fun c ↦ by simp }
    · simp only [φ', dite_eq_right hij]
      have := starIso_lin i (U' i ⊓ U' j) (le_inf inf_le_left (hU'_inter_le_zero hij))
      have := starIso_lin j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij))
      have : IsLinear (R := O) (starIso j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij))).symm.hom :=
        isLinear_inv (O := O) (starIso j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij)))
      exact isLinear_comp (O := O) _ _
  have hφ'_cocycle (i j k : J) :
      overRestrictMap (φ' i j).hom (inf_le_left : U' i ⊓ U' j ⊓ U' k ≤ U' i ⊓ U' j) ≫
      overRestrictMap (φ' j k).hom (le_inf (inf_le_left.trans inf_le_right) inf_le_right) =
      overRestrictMap (φ' i k).hom (le_inf (inf_le_left.trans inf_le_left) inf_le_right) := by
    by_cases hij : i = j
    · subst hij
      simp only [φ', ↓reduceDIte, Iso.refl_hom, overRestrictMap_id, Category.id_comp]
    · by_cases hjk : j = k
      · subst hjk
        simp only [φ', ↓reduceDIte, Iso.refl_hom, overRestrictMap_id, Category.comp_id]
      · by_cases hik : i = k
        · subst hik
          simp only [φ', dite_eq_right hij, dite_eq_right hjk, ↓reduceDIte, Iso.refl_hom, overRestrictMap_id,
            Iso.trans_hom, Iso.symm_hom, overRestrictMap_comp]
          have h1 := starIso_res i (U' i ⊓ U' j) (U' i ⊓ U' j ⊓ U' i)
            (le_inf inf_le_left (hU'_inter_le_zero hij)) inf_le_left
          have h2 := starIso_res j (U' i ⊓ U' j) (U' i ⊓ U' j ⊓ U' i)
            (le_inf inf_le_right (hU'_inter_le_zero hij)) inf_le_left
          have h3 := starIso_res j (U' j ⊓ U' i) (U' i ⊓ U' j ⊓ U' i)
            (le_inf inf_le_left (hU'_inter_le_zero hjk)) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          have h4 := starIso_res i (U' j ⊓ U' i) (U' i ⊓ U' j ⊓ U' i)
            (le_inf inf_le_right (hU'_inter_le_zero hjk)) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          have hinv_j : overRestrictMap (starIso j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij))).inv
              (inf_le_left : U' i ⊓ U' j ⊓ U' i ≤ U' i ⊓ U' j) =
              (starIso j (U' i ⊓ U' j ⊓ U' i) (inf_le_left.trans (le_inf inf_le_right (hU'_inter_le_zero hij)))).inv := by
            rw [← cancel_epi (starIso j (U' i ⊓ U' j ⊓ U' i)
                (inf_le_left.trans (le_inf inf_le_right (hU'_inter_le_zero hij)))).hom,
                Iso.hom_inv_id, ← h2, ← overRestrictMap_comp, Iso.hom_inv_id, overRestrictMap_id]
          have hinv_i : overRestrictMap (starIso i (U' j ⊓ U' i) (le_inf inf_le_right (hU'_inter_le_zero hjk))).inv
              (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U' i ⊓ U' j ⊓ U' i ≤ U' j ⊓ U' i) =
              (starIso i (U' i ⊓ U' j ⊓ U' i)
                ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hjk)))).inv := by
            rw [← cancel_epi (starIso i (U' i ⊓ U' j ⊓ U' i)
                ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hjk)))).hom,
                Iso.hom_inv_id, ← h4, ← overRestrictMap_comp, Iso.hom_inv_id, overRestrictMap_id]
          rw [h1, hinv_j, h3, hinv_i, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
        · simp only [φ', dite_eq_right hij, dite_eq_right hjk, dite_eq_right hik, Iso.trans_hom,
            Iso.symm_hom, overRestrictMap_comp]
          have h1 := starIso_res i (U' i ⊓ U' j) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_left (hU'_inter_le_zero hij)) inf_le_left
          have h2 := starIso_res j (U' i ⊓ U' j) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_right (hU'_inter_le_zero hij)) inf_le_left
          have h3 := starIso_res j (U' j ⊓ U' k) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_left (hU'_inter_le_zero hjk)) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          have h4 := starIso_res k (U' j ⊓ U' k) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_right (hU'_inter_le_zero hjk)) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          have h5 := starIso_res i (U' i ⊓ U' k) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_left (hU'_inter_le_zero hik)) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          have h6 := starIso_res k (U' i ⊓ U' k) (U' i ⊓ U' j ⊓ U' k)
            (le_inf inf_le_right (hU'_inter_le_zero hik)) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          have hinv_j : overRestrictMap (starIso j (U' i ⊓ U' j) (le_inf inf_le_right (hU'_inter_le_zero hij))).inv
              (inf_le_left : U' i ⊓ U' j ⊓ U' k ≤ U' i ⊓ U' j) =
              (starIso j (U' i ⊓ U' j ⊓ U' k)
                (inf_le_left.trans (le_inf inf_le_right (hU'_inter_le_zero hij)))).inv := by
            rw [← cancel_epi (starIso j (U' i ⊓ U' j ⊓ U' k)
                (inf_le_left.trans (le_inf inf_le_right (hU'_inter_le_zero hij)))).hom,
                Iso.hom_inv_id, ← h2, ← overRestrictMap_comp, Iso.hom_inv_id, overRestrictMap_id]
          have hinv_k : overRestrictMap (starIso k (U' j ⊓ U' k) (le_inf inf_le_right (hU'_inter_le_zero hjk))).inv
              (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U' i ⊓ U' j ⊓ U' k ≤ U' j ⊓ U' k) =
              (starIso k (U' i ⊓ U' j ⊓ U' k)
                ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hjk)))).inv := by
            rw [← cancel_epi (starIso k (U' i ⊓ U' j ⊓ U' k)
                ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hjk)))).hom,
                Iso.hom_inv_id, ← h4, ← overRestrictMap_comp, Iso.hom_inv_id, overRestrictMap_id]
          have hinv_k' : overRestrictMap (starIso k (U' i ⊓ U' k) (le_inf inf_le_right (hU'_inter_le_zero hik))).inv
              (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U' i ⊓ U' j ⊓ U' k ≤ U' i ⊓ U' k) =
              (starIso k (U' i ⊓ U' j ⊓ U' k)
                ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hik)))).inv := by
            rw [← cancel_epi (starIso k (U' i ⊓ U' j ⊓ U' k)
                ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
                  (le_inf inf_le_right (hU'_inter_le_zero hik)))).hom,
                Iso.hom_inv_id, ← h6, ← overRestrictMap_comp, Iso.hom_inv_id, overRestrictMap_id]
          rw [h1, hinv_j, h3, hinv_k, h5, hinv_k', Category.assoc, Iso.inv_hom_id_assoc]
  let D : AbelianGlueData S U' :=
    { hU := hU'_cover
      A := A'
      φ := φ'
      φ_self := hφ'_self
      φ_cocycle := hφ'_cocycle
      abelian := instAb'
      φ_add := fun i j ↦ (hφ'_lin i j).toIsAddMonHom }
  let _ : AddMonObj D.glued := D.instAddMonObj
  let _ : IsCommAddMonObj D.glued := D.instIsCommAddMonObj
  let _ : AddGrpObj D.glued := D.instAddGrpObj
  let _ : IsAbelianScheme D.glued := D.instIsAbelianScheme
  let _ : ModuleObj O D.glued := D.gluedModuleObj hφ'_lin
  refine ⟨D.glued, inferInstance, inferInstance, D.pullbackIso none, ?_⟩
  refine { toIsAddMonHom := D.instIsAddMonHom_pullbackIso none, smul_id_comp := fun c ↦ ?_ }
  have hpb := D.pullback_map_gluedEndo hφ'_lin c none
  have hsmul_pb : (c • 𝟙 ((Over.pullback (U' none).ι).obj D.glued)) =
      (Over.pullback (U' none).ι).map (D.gluedEndo hφ'_lin c) := by
    have hc := New.Variety.isGroupBaseChange_counit (O := O) (A := D.glued) (U' none).ι
    apply hc.pointEquiv.injective
    rw [hc.pointEquiv.map_smul]
    change c • ((Over.map (U' none).ι).map (𝟙 _) ≫ AbelianGlueData.overCounit (U' none).ι D.glued) =
      (Over.map (U' none).ι).map ((Over.pullback (U' none).ι).map (D.gluedEndo hφ'_lin c)) ≫
        AbelianGlueData.overCounit (U' none).ι D.glued
    rw [AbelianGlueData.map_pullback_counit_nat, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  rw [hsmul_pb, hpb]
  simp only [AbelianGlueData.localEndo, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ModuleObj.comp_smul]

/-- Every nonempty open subset `U₀` of `Spec R` (for a Dedekind domain `R` with fraction field `K`)
contains the generic point, so `specMap (algebraMap R K)` factors uniquely through `U₀.ι`. -/
def genericInclOfNonempty {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (U₀ : (Spec (CommRingCat.of R)).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of R))).Nonempty) :
    Spec (CommRingCat.of K) ⟶ (U₀ : Scheme.{0}) :=
  IsOpenImmersion.lift U₀.ι (specMap (algebraMap R K)) (by
    rintro _ ⟨x, rfl⟩
    let botPt : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    have hbot : botPt ∈ U₀ := by
      by_contra hnot
      obtain ⟨_, hcl⟩ := DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty U₀ hU₀
      have hmax : (⊥ : Ideal R).IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal botPt).mp (hcl botPt hnot)
      obtain ⟨y, hy⟩ := hU₀
      have hy_bot : y = botPt := by
        apply PrimeSpectrum.ext
        exact (hmax.eq_of_le y.isPrime.ne_top bot_le).symm
      exact hnot (hy_bot ▸ hy)
    have hker : RingHom.ker (algebraMap R K) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot (algebraMap R K)).mp (IsFractionRing.injective R K)
    have hx_bot : (specMap (algebraMap R K)) x = botPt := by
      apply PrimeSpectrum.ext
      have : x.asIdeal.IsPrime := x.isPrime
      have hx0 : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime x.asIdeal
      change Ideal.comap (algebraMap R K) x.asIdeal = ⊥
      rw [hx0, ← RingHom.ker_eq_comap_bot, hker]
    exact ⟨⟨(specMap (algebraMap R K)) x, hx_bot ▸ hbot⟩, rfl⟩)

@[simp, reassoc]
lemma genericInclOfNonempty_comp {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (U₀ : (Spec (CommRingCat.of R)).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of R))).Nonempty) :
    genericInclOfNonempty (K := K) U₀ hU₀ ≫ U₀.ι = specMap (algebraMap R K) :=
  IsOpenImmersion.lift_fac _ _ _

/-- **Generic-Fibre Global Good Reduction Gluing Corollary:**
Under the hypotheses of `exists_global_abelianScheme_of_local_models` (with `U₀` nonempty and `K`
the fraction field of the Dedekind domain `R`), the glued global abelian scheme
`G : Over (Spec (CommRingCat.of R))` has its generic fibre `(Over.pullback (specMap (algebraMap R K))).obj G`
`O`-linearly isomorphic as a commutative group scheme to the generic fibre of `A₀`. -/
theorem exists_global_abelianScheme_of_local_models_genericFibre
    {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {O : Type} [Ring O]
    (U₀ : (Spec (CommRingCat.of R)).Opens)
    (hU₀ : (U₀ : Set (Spec (CommRingCat.of R))).Nonempty)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (U_loc : ∀ _w : {x : Spec (CommRingCat.of R) // x ∉ U₀}, (Spec (CommRingCat.of R)).Opens)
    (hw_mem : ∀ w, w.1 ∈ U_loc w)
    (A_loc : ∀ w, Over (U_loc w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A_loc w)] [∀ w, ModuleObj O (A_loc w)]
    (W_loc : ∀ _w : {x : Spec (CommRingCat.of R) // x ∉ U₀}, (Spec (CommRingCat.of R)).Opens)
    (hW_ne : ∀ w, (W_loc w : Set (Spec (CommRingCat.of R))).Nonempty)
    (hW_le_loc : ∀ w, W_loc w ≤ U_loc w)
    (hW_le_zero : ∀ w, W_loc w ≤ U₀)
    (ψ : ∀ w, overRestrict (A_loc w) (hW_le_loc w) ≅ overRestrict A₀ (hW_le_zero w))
    (hψ_lin : ∀ w, IsLinear (R := O) (ψ w).hom) :
    ∃ (G : Over (Spec (CommRingCat.of R))) (_ : IsAbelianScheme G) (_ : ModuleObj O G),
      ∃ (eK : (Over.pullback (specMap (algebraMap R K))).obj G ≅
          (Over.pullback (genericInclOfNonempty (K := K) U₀ hU₀)).obj A₀),
        IsLinear (R := O) eK.hom := by
  obtain ⟨G, hG_ab, hG_mod, e₀, he₀_lin⟩ :=
    exists_global_abelianScheme_of_local_models U₀ A₀ U_loc hw_mem A_loc W_loc hW_ne
      hW_le_loc hW_le_zero ψ hψ_lin
  let gIncl := genericInclOfNonempty (K := K) U₀ hU₀
  -- Pullback transitivity along `gIncl ≫ U₀.ι = specMap (algebraMap R K)`
  let eTrans : (Over.pullback (specMap (algebraMap R K))).obj G ≅
      (Over.pullback gIncl).obj ((Over.pullback U₀.ι).obj G) :=
    { hom := Over.homMk
        (pullback.lift
          (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ gIncl)
            (by rw [Category.assoc, genericInclOfNonempty_comp, pullback.condition]))
          (pullback.snd _ _) (by simp))
        (by simp)
      inv := Over.homMk
        (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
          (by
            rw [Category.assoc, pullback.condition, ← Category.assoc]
            change (pullback.fst (pullback.snd G.hom U₀.ι) gIncl ≫ pullback.snd G.hom U₀.ι) ≫ U₀.ι = _
            rw [pullback.condition, Category.assoc, genericInclOfNonempty_comp]
            rfl))
        (by simp)
      hom_inv_id := by ext1; apply pullback.hom_ext <;> simp
      inv_hom_id := by
        ext1
        apply pullback.hom_ext
        · apply pullback.hom_ext <;> simp [pullback.condition]
        · simp }
  have htrans_lin : IsLinear (R := O) eTrans.hom := by
    have h1 := New.Variety.isGroupBaseChange_counit (O := O) (A := G) (specMap (algebraMap R K))
    have h2 := New.Variety.isGroupBaseChange_counit (O := O) (A := G) U₀.ι
    have h3 := New.Variety.isGroupBaseChange_counit (O := O) (A := (Over.pullback U₀.ι).obj G) gIncl
    let i_eq (T : Over (Spec (CommRingCat.of K))) :
        (Over.map U₀.ι).obj ((Over.map gIncl).obj T) ⟶ (Over.map (specMap (algebraMap R K))).obj T :=
      Over.homMk (𝟙 T.left) (by simp [Over.map, gIncl, genericInclOfNonempty_comp])
    have h_pt (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ (Over.pullback (specMap (algebraMap R K))).obj G) :
        h2.pointEquiv (h3.pointEquiv (x ≫ eTrans.hom)) = i_eq T ≫ h1.pointEquiv x := by
      ext1
      simp [i_eq, IsGroupBaseChange.pointEquiv_apply, eTrans, Over.mapPullbackAdj]
    have h_add : IsAdditive eTrans.hom := by
      apply isAdditive_of_universal
      apply h3.pointEquiv.injective
      apply h2.pointEquiv.injective
      rw [h3.pointEquiv.map_add, h2.pointEquiv.map_add, h_pt, h_pt, h_pt,
          h1.pointEquiv.map_add, comp_add]
    refine { toIsAddMonHom := h_add, smul_id_comp := fun c ↦ ?_ }
    apply h3.pointEquiv.injective
    apply h2.pointEquiv.injective
    rw [h3.pointEquiv.map_smul, h2.pointEquiv.map_smul, h_pt, ← Category.id_comp eTrans.hom, h_pt,
        h1.pointEquiv.map_smul, ModuleObj.comp_smul]
  have hmap_lin : IsLinear (R := O) ((Over.pullback gIncl).map e₀.hom) :=
    pullback_map_isLinear (O := O) gIncl e₀.hom
  refine ⟨G, hG_ab, hG_mod, eTrans ≪≫ (Over.pullback gIncl).mapIso e₀, ?_⟩
  exact isLinear_comp (O := O) eTrans.hom ((Over.pullback gIncl).map e₀.hom)

/-- An isomorphism of the original groups induces a linear isomorphism of
any two specified cartesian group models over the same base change. -/
theorem IsGroupBaseChange.exists_linearIso {S S' : Scheme.{0}} {R : Type} [Ring R] {f : S' ⟶ S}
    {A B : Over S} [AddObj A] [AddObj B] [ModuleObj R A] [ModuleObj R B]
    {X Y : Over S'} [AddObj X] [AddObj Y] [ModuleObj R X] [ModuleObj R Y]
    {π : (Over.map f).obj X ⟶ A} {ρ : (Over.map f).obj Y ⟶ B}
    (hX : IsGroupBaseChange (R := R) f π) (hY : IsGroupBaseChange (R := R) f ρ)
    (e : A ≅ B) [IsLinear (R := R) e.hom] :
    ∃ j : X ≅ Y, IsLinear (R := R) j.hom ∧ IsLinear (R := R) j.inv := by
  obtain ⟨v, comm, hv, -⟩ := hX.exists_hom_baseChange hY (𝟙 _) e.hom
  have natural {T : Over S'} (x : T ⟶ X) : hY.pointEquiv (x ≫ v) = hX.pointEquiv x ≫ e.hom := by
    simpa using comm x
  let inv : Y ⟶ X := hX.pointEquiv.symm (hY.pointEquiv (𝟙 Y) ≫ e.inv)
  have right : inv ≫ v = 𝟙 Y := hY.pointEquiv.injective (by simp [natural, inv])
  have left : v ≫ inv = 𝟙 X := by
    apply hX.pointEquiv.injective
    apply (cancel_mono e.hom).mp
    rw [← natural, ← natural, Category.assoc, right, Category.comp_id, Category.id_comp]
  let j : X ≅ Y := ⟨v, inv, left, right⟩
  have : IsLinear (R := R) j.hom := hv
  exact ⟨j, hv, isLinear_inv (O := R) j⟩

end New
