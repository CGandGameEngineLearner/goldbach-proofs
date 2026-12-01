import Lib.Shimura.WeakNeron.Birational.Jacobian
import Lib.CM.Colmez.TangentRestriction
import Lib.General.Geometry.LineBundleExtension

/-! # Infinitesimal translations in an étale chart at zero -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory CommRingCat
open TrivSqZeroExt
namespace New.WeakNeron.InfTranslation
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {n : ℕ} {V : A.left.Opens}
  {z : Fin n → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
  (h0 : LandsIn (0 : 𝟙_ (Over S) ⟶ A).left V)

include h0 in
theorem zero_landsIn {T : Scheme.{0}} (s : T ⟶ S) : LandsIn (0 : Over.mk s ⟶ A).left V := by
  exact h0.comp s

variable {B C : CommRingCat.{0}} (e : B ⟶ C) (r : C ⟶ B) [hr : IsSqZeroExt r]
  (x : Spec B ⟶ A.left) (v : Fin n → C) (hv : ∀ i, r (v i) = 0)

/-- The point reducing to the identity with prescribed infinitesimal coordinates. -/
def tangent : Over.mk (Spec.map e ≫ x ≫ A.hom) ⟶ A :=
  (hz.existsUnique_tangentCoords_eq (zero_landsIn h0 _) hr v hv).choose

theorem tangent_spec : IsInfinitesimal r (tangent hz h0 e r x v hv) ∧
    tangentCoords z (tangent hz h0 e r x v hv) = v :=
  (hz.existsUnique_tangentCoords_eq (zero_landsIn h0 _) hr v hv).choose_spec.1

/-- Translate the constant lift of a point by the chosen tangent vector. -/
def step : Over.mk (Spec.map e ≫ x ≫ A.hom) ⟶ A :=
  tangent hz h0 e r x v hv + Over.homMk (Spec.map e ≫ x) (by simp)

theorem step_reduces (hs : e ≫ r = 𝟙 B) : Spec.map r ≫ (step hz h0 e r x v hv).left = x := by
  let p : Over.mk (Spec.map r ≫ Spec.map e ≫ x ≫ A.hom) ⟶
      Over.mk (Spec.map e ≫ x ≫ A.hom) := Over.homMk (Spec.map r)
  rw [show Spec.map r ≫ (step hz h0 e r x v hv).left =
      (p ≫ step hz h0 e r x v hv).left from rfl, step, comp_add]
  have ht : p ≫ tangent hz h0 e r x v hv = 0 := (tangent_spec hz h0 e r x v hv).1
  rw [ht, zero_add]
  change Spec.map r ≫ Spec.map e ≫ x = x
  rw [← Spec.map_comp_assoc, hs, Spec.map_id, Category.id_comp]

theorem step_landsIn (hs : e ≫ r = 𝟙 B) {W : A.left.Opens} (hx : LandsIn x W) :
    LandsIn (step hz h0 e r x v hv).left W :=
  hr.landsIn_of_comp ((step_reduces hz h0 e r x v hv hs).symm ▸ hx)

variable {B' C' : CommRingCat.{0}} (e' : B' ⟶ C') (r' : C' ⟶ B') [hr' : IsSqZeroExt r']
  (x' : Spec B' ⟶ A.left) (v' : Fin n → C') (hv' : ∀ i, r' (v' i) = 0)

/-- An arrow of split square-zero extensions transports a translated point to the translated
point with the induced infinitesimal coordinates. -/
theorem step_natural (b : B ⟶ B') (c : C ⟶ C') (he : e ≫ c = b ≫ e')
    (hrc : c ≫ r' = r ≫ b) (hx : Spec.map b ≫ x = x') (hvc : ∀ i, c (v i) = v' i) :
    Spec.map c ≫ (step hz h0 e r x v hv).left = (step hz h0 e' r' x' v' hv').left := by
  have heq : Spec.map c ≫ Spec.map e ≫ x = Spec.map e' ≫ x' := by
    rw [← Spec.map_comp_assoc, he, Spec.map_comp_assoc, hx]
  let p : Over.mk (Spec.map e' ≫ x' ≫ A.hom) ⟶ Over.mk (Spec.map e ≫ x ≫ A.hom) :=
    Over.homMk (Spec.map c) (by
      change Spec.map c ≫ Spec.map e ≫ x ≫ A.hom = Spec.map e' ≫ x' ≫ A.hom
      simpa only [Category.assoc] using heq =≫ A.hom)
  have ht := (tangent_spec hz h0 e r x v hv).1
  have h1 : IsInfinitesimal r' (p ≫ tangent hz h0 e r x v hv) := ht.precomp p rfl b hrc
  have h2 : tangentCoords z (p ≫ tangent hz h0 e r x v hv) = v' := by
    rw [IsEtaleChart.tangentCoords_comp (zero_landsIn h0 _) ht p rfl, (tangent_spec hz h0 e r x v hv).2]
    exact funext hvc
  have h : p ≫ tangent hz h0 e r x v hv = tangent hz h0 e' r' x' v' hv' :=
    (hz.existsUnique_tangentCoords_eq (zero_landsIn h0 _) hr' v' hv').unique
      ⟨h1, h2⟩ (tangent_spec hz h0 e' r' x' v' hv')
  change (p ≫ step hz h0 e r x v hv).left = _
  congr 1
  rw [step, comp_add, h, step]
  congr 1
  apply Over.OverMorphism.ext
  exact heq

end New.WeakNeron.InfTranslation
