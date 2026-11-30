import Lib.Shimura.WeakNeron.Birational.InfinitesimalTranslation

/-! # Invariant vector fields from infinitesimal group translations -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory CommRingCat
open TrivSqZeroExt New.PointFn
namespace New.WeakNeron.InfTranslation
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A] {n : ℕ} {V : A.left.Opens}
  {z : Fin n → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
  (h0 : LandsIn (0 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left V)

abbrev inc (B : CommRingCat.{0}) : B ⟶ .of (DualNumber B) := ofHom (inlHom B B)

abbrev red (B : CommRingCat.{0}) : CommRingCat.of (DualNumber B) ⟶ B :=
  ofHom (fstHom B B B).toRingHom

def dir (i : Fin n) (B : CommRingCat.{0}) (j : Fin n) : DualNumber B :=
  inr (if j = i then 1 else 0)

def moved (i : Fin n) (B : CommRingCat.{0}) (x : Spec B ⟶ A.left) : Spec (.of (DualNumber B)) ⟶ A.left :=
  (step hz h0 (inc B) (red B) x (dir i B) (fun _ => rfl)).left

theorem moved_reduces (i : Fin n) (B : CommRingCat.{0}) (x : Spec B ⟶ A.left) :
    Spec.map (red B) ≫ moved hz h0 i B x = x :=
  step_reduces hz h0 _ _ _ _ _ rfl

theorem moved_landsIn (i : Fin n) (B : CommRingCat.{0}) (x : Spec B ⟶ A.left) {U : A.left.Opens}
    (hx : LandsIn x U) : LandsIn (moved hz h0 i B x) U :=
  step_landsIn hz h0 _ _ _ _ _ rfl hx

theorem moved_natural (i : Fin n) {B C : CommRingCat.{0}} (φ : B ⟶ C) (x : Spec B ⟶ A.left) :
    Spec.map (ofHom (Arakelov.dualMap φ.hom)) ≫ moved hz h0 i B x =
      moved hz h0 i C (Spec.map φ ≫ x) := by
  apply step_natural hz h0 _ _ _ _ _ _ _ _ _ _ φ (ofHom (Arakelov.dualMap φ.hom))
  · exact CommRingCat.hom_ext (Arakelov.dualMap_comp_inlHom φ.hom)
  · exact CommRingCat.hom_ext (Arakelov.fstHom_comp_dualMap φ.hom)
  · rfl
  · intro j
    by_cases hj : j = i <;> simp [dir, Arakelov.dualMap, hj]

def derivFn (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) : PointFn A.left :=
  fun B x => (PointFn.ofSection s _ (moved hz h0 i B x)).snd

theorem derivFn_regular (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) :
    (derivFn hz h0 i s).IsRegularOn U := by
  intro B C φ x hx
  simp only [derivFn, ← moved_natural hz h0 i φ x,
    PointFn.isRegularOn_ofSection s _ _ (moved_landsIn hz h0 i B x hx)]
  exact Arakelov.snd_dualMap _ _

def sectionDer (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) : Γ(A.left, U) :=
  (derivFn_regular hz h0 i s).exists_ofSection.choose

theorem eval_der (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) (B : CommRingCat.{0})
    (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
    PointFn.ofSection (sectionDer hz h0 i s) B x = (PointFn.ofSection s _ (moved hz h0 i B x)).snd :=
  (derivFn_regular hz h0 i s).exists_ofSection.choose_spec B x hx

theorem fst_moved (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) (B : CommRingCat.{0})
    (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
    (PointFn.ofSection s _ (moved hz h0 i B x)).fst = PointFn.ofSection s B x := by
  have h := PointFn.isRegularOn_ofSection s (red B) _ (moved_landsIn hz h0 i B x hx)
  rw [moved_reduces] at h
  exact h.symm

/-- The invariant vector field defined by the coordinate direction at the identity. -/
def field (i : Fin n) : VF A where
  D U := AddMonoidHom.mk' (sectionDer hz h0 i) (fun a b => by
    apply PointFn.section_ext_of_points
    intro B x hx
    rw [eval_der hz h0 i _ B x hx]
    simp only [map_add (f := PointFn.ofSection), Pi.add_apply, snd_add,
      eval_der hz h0 i _ B x hx])
  leibniz U a b := by
    apply PointFn.section_ext_of_points
    intro B x hx
    change PointFn.ofSection (sectionDer hz h0 i (a*b)) B x = _
    simp only [eval_der hz h0 i _ B x hx, map_mul (f := PointFn.ofSection), map_add (f := PointFn.ofSection),
      Pi.mul_apply, Pi.add_apply, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, fst_moved hz h0 i _ B x hx, AddMonoidHom.mk'_apply]
    ring
  const U c := by
    apply PointFn.section_ext_of_points
    intro B x hx
    rw [show (AddMonoidHom.mk' _ _) _ = sectionDer hz h0 i (cstK A U c) from rfl,
      eval_der hz h0 i _ B x hx]
    change (PointFn.ofSection (A.hom.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of K)).inv c)) _
      (moved hz h0 i B x)).snd = _
    rw [PointFn.ofSection_appLE _ _ _ (moved_landsIn hz h0 i B x hx)]
    have hbase : moved hz h0 i B x ≫ A.hom = Spec.map (inc B) ≫ x ≫ A.hom := Over.w _
    rw [hbase, PointFn.isRegularOn_ofSection _ (inc B) _ landsIn_top]
    simp [inc, PointFn.ofSection_eq hx]
  res U W h a := by
    apply PointFn.section_ext_of_points
    intro B x hx
    let ρ := A.left.presheaf.map (homOfLE h).op
    change PointFn.ofSection (sectionDer hz h0 i (ρ a)) B x = PointFn.ofSection (ρ (sectionDer hz h0 i a)) B x
    exact (eval_der hz h0 i _ B x hx).trans ((congrArg snd
      (PointFn.ofSection_map a (homOfLE h).op (moved_landsIn hz h0 i B x hx))).trans
      ((eval_der hz h0 i a B x (hx.mono h)).symm.trans
      (PointFn.ofSection_map (sectionDer hz h0 i a) (homOfLE h).op hx).symm))

theorem eval_field (i : Fin n) {U : A.left.Opens} (s : Γ(A.left, U)) (B : CommRingCat.{0})
    (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
    PointFn.ofSection ((field hz h0 i).D U s) B x = (PointFn.ofSection s _ (moved hz h0 i B x)).snd :=
  eval_der hz h0 i s B x hx

end New.WeakNeron.InfTranslation
